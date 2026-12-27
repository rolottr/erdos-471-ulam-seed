// g++ -O3 -std=c++20 -march=native regenerate.cpp -o regenerate
#include "proth.hpp"
#include "sha256.hpp"
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

using namespace std;
namespace fs = std::filesystem;
using Clock = chrono::steady_clock;
constexpr W interval=1000000, audit_size=128;

U number(string_view s) {
    U n=0;
    require(!s.empty(),"missing number");
    for (char c : s) {
        require(c>='0' && c<='9' && n<=(~U(0)-(c-'0'))/10,"invalid number");
        n=10*n+(c-'0');
    }
    return n;
}

int self_test(bool plant) {
    Search search(residues[0]);
    auto x=search.next(low-width);
    require(x.fields()=="414999933323399135233\t35\t12078087699\t5","initial witness");
    SHA256 h;
    h.append(x.bytes());
    require(h.digest()=="4a829157d52a7d5e151cd8ccc08f0acb7984208a96467fe4b0d3fd0533c9c102","hash");
    auto y=search.next(x.p);
    require(!search.valid(y.p-step-1,y) && search.valid(y.p-step,y),"window");
    if (plant) x.a=2;
    if (!search.valid(low-width,x)) {
        cerr<<"VIOLATION: witness at index 0\n";
        return 10;
    }
    require(!plant,"accepted planted witness");
    cout<<"CONTROL_OK\n";
    return 0;
}

void benchmark() {
    Search search(residues[0]);
    U prev=high*9/10;
    SHA256 h,b;
    auto begin=Clock::now();
    for (W n=1;; ++n) {
        auto x=search.next(prev);
        prev=x.p;
        h.append(x.bytes());
        b.append(x.bytes());
        if (n%65536==0 && Clock::now()-begin>=chrono::seconds(60)) {
            cout<<n<<" in "<<chrono::duration<double>(Clock::now()-begin).count()
                <<" s "<<h.digest()<<" "<<b.digest()<<endl;
            break;
        }
    }
}

// One independently replayable short slice per segment. Determine its
// start before generating the segment, using only the preceding prefix.
struct Audit {
    W left=0, right=0;
    SHA256 hash;
    string data;
    void start(W i, const Rung &x, const string &prefix) {
        W n=min<U>(interval,(high-x.p+step-1)/step);
        W size=min(n,audit_size);
        left=i+stoull(prefix.substr(0,16),nullptr,16)%(n-size+1);
        right=left+size;
        hash=SHA256{};
        data.clear();
        if (left==i) observe(i,x);
    }
    void observe(W i, const Rung &x) {
        if (i==left) data=decimal(i)+"\t"+x.fields();
        if (left<i && i<=right) hash.append(x.bytes());
        if (i==right) data+="\t"+decimal(i)+"\t"+x.fields()+"\t"+hash.digest();
    }
};

void save(const fs::path &dir, string &manifest, const string &name, const string &text) {
    ofstream out;
    out.exceptions(ios::badbit|ios::failbit);
    out.open(dir/name,ios::binary);
    out<<text;
    out.close();
    manifest+=SHA256{}.digest(text)+"  "+name+"\n";
}

void regenerate(unsigned id, const fs::path &dir) {
    Search s(residues[id]);
    fs::create_directories(dir);
    U prev=low-width, first=0;
    W smallest=step, largest=0;
    SHA256 prefix,block;
    Audit audit;
    string chain(64,'0'), checkpoints, samples;
    for (W i=0;; ++i) {
        Rung x=s.next(prev);
        if (!i) first=x.p;
        else {
            W gap=x.p-prev;
            smallest=min(smallest,gap);
            largest=max(largest,gap);
            if (i>=audit.left && i<=audit.right) audit.observe(i,x);
        }
        prev=x.p;
        auto bytes=x.bytes();
        prefix.append(bytes);
        block.append(bytes);
        if (i%interval && x.p<high) continue;
        string digest=prefix.digest();
        string cp=decimal(i)+"\t"+x.fields()+"\t"+digest+"\t"+prefix.state()+"\t"+block.digest()+"\n";
        checkpoints+=cp;
        if (i) require(i>=audit.right && !audit.data.empty(),"missing audit");
        chain=SHA256{}.digest(chain+"\n"+cp+audit.data+"\n");
        samples+=decimal(i)+"\t"+chain+(i ? "\t"+audit.data : "")+"\n";
        if (x.p>=high) {
            string summary=decimal(s.r)+"\t"+decimal(first)+"\t"+decimal(x.p)+"\t"+decimal(i+1)
                          +"\t"+decimal(smallest)+"\t"+decimal(largest)+"\t0\t"+digest+"\n";
            string stem="class_"+decimal(s.r), shard="shard_"+decimal(id), manifest;
            save(dir,manifest,stem+".checkpoints.tsv",checkpoints);
            save(dir,manifest,stem+".summary",summary);
            save(dir,manifest,shard+".audit.tsv",samples);
            save(dir,manifest,shard+".sha256",manifest);
            cout<<summary;
            return;
        }
        block=SHA256{};
        audit.start(i,x,digest);
    }
}

void segment(unsigned id, const fs::path &dir, W start) {
    Search s(residues[id]);
    ifstream input(dir/("class_"+decimal(s.r)+".checkpoints.tsv"));
    string line;
    while (getline(input,line)) {
        if (!line.starts_with(decimal(start)+"\t")) continue;
        istringstream row(line);
        W i,end;
        Rung x{};
        string p;
        require(bool(row>>i>>p>>x.m>>x.k>>x.a),"bad checkpoint");
        x.p=number(p);
        require(x.p>low-width && s.valid(x.p-1,x),"invalid initial witness");
        require(bool(getline(input,line)),"missing endpoint");
        istringstream last(line);
        require(bool(last>>end) && end>i && end-i<=interval,"bad segment length");
        SHA256 block;
        for (; i<end; ++i) {
            x=s.next(x.p);
            block.append(x.bytes());
        }
        require(line.starts_with(decimal(end)+"\t"+x.fields()+"\t") &&
                line.ends_with("\t"+block.digest()),"segment mismatch");
        cout<<"PASS r="<<s.r<<" "<<start<<".."<<end<<" "<<block.digest()<<endl;
        return;
    }
    throw runtime_error("unknown checkpoint");
}

int main(int argc,char **argv) try {
    if (argc==2 && string_view(argv[1])=="--self-test") return self_test(false);
    if (argc==2 && string_view(argv[1])=="--fault") return self_test(true);
    if (argc==2 && string_view(argv[1])=="--benchmark") { benchmark(); return 0; }
    require((argc==5 || argc==7) && string_view(argv[1])=="--class-id" &&
            string_view(argv[3])=="--dir" && (argc==5 || string_view(argv[5])=="--segment"),
            "usage: regenerate --class-id 0..27 --dir OUTPUT [--segment START]");
    U id=number(argv[2]);
    require(id<28,"class id");
    if (argc==5) regenerate(id,argv[4]);
    else {
        U index=number(argv[6]);
        require(index<1000000000,"segment start");
        segment(id,argv[4],index);
    }
} catch (const exception &e) {
    cerr<<"ERROR: "<<e.what()<<endl;
    return 1;
}
