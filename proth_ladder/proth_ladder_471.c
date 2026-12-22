#define _POSIX_C_SOURCE 200809L
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef __uint128_t U;
typedef uint64_t W;
#define ONE ((U)1)
#define LO ((U)415 * 1000000000000000000ULL)
#define HI ((U)1000000000 * 1000000000000000000ULL)
#define WIDTH 4000000000000000000ULL
#define STEP (WIDTH - 20000)
#define NEED(x) do { if (!(x)) { fprintf(stderr,"failed at %d: %s\n",__LINE__,#x); exit(1); } } while (0)
static const unsigned classes[] = {
#include "residues.inc"
};
_Static_assert(sizeof classes / sizeof *classes == 28, "class count");
_Static_assert(HI + WIDTH < (ONE << 90), "range");

static double now(void) {
    struct timespec t;
    NEED(!clock_gettime(CLOCK_MONOTONIC, &t));
    return t.tv_sec + 1e-9*t.tv_nsec;
}

static char *dec(U x, char s[40]) {
    char *end = s+39;
    *end = 0;
    do { *--end = '0'+x%10; x/=10; } while (x);
    return end;
}
#define DEC(x) dec((x),(char[40]){0})

static U number(const char *s) {
    U n = 0;
    NEED(*s);
    for (; *s; s++) {
        NEED(*s >= '0' && *s <= '9' && n <= (~(U)0 - (*s-'0'))/10);
        n = n*10 + (*s-'0');
    }
    return n;
}

static W inverse(W n) {
    W x = n;
    for (int i=0; i<5; i++) x *= 2 - n*x;
    return x;
}

typedef struct { U p, one; W inv; } Mont;
static inline Mont setup(U p) {
    return (Mont){p, (-p)%p, -inverse((W)p)};
}

// B=2^64. Each round cancels the low limb by adding q*p.
// For t0 != 0 the two low halves sum to B. The first quotient
// is < 2p, so t + a1*b < 2^91 + 2^116 fits, as does the final
// quotient (< 2p). Word products for q and inverses wrap by design.
static inline U mont_mul(Mont n, U a, U b) {
    W a0=a, a1=a>>64, b0=b, b1=b>>64, p0=n.p, p1=n.p>>64;
    U t=(U)a0*b0;
    W q=(W)t*n.inv;
    U s=(t>>64)+(((U)q*p0)>>64)+((W)t!=0)+(U)a0*b1+(U)q*p1;
    t=s+(U)a1*b;
    q=(W)t*n.inv;
    s=(t>>64)+(((U)q*p0)>>64)+((W)t!=0)+(U)q*p1;
    return s>=n.p ? s-n.p : s;
}

static U to_mont(Mont n, U x) {
    // one*2^32 fits. Two Montgomery squarings give R^2.
    U y=(n.one<<32)%n.p;
    y=mont_mul(n,y,y);
    return mont_mul(n,x,mont_mul(n,y,y));
}

static inline U power(Mont n, unsigned a, U e) {
    U base=n.one*a%n.p, v=base;
    unsigned top=(e>>64) ? 127-__builtin_clzll(e>>64) : 63-__builtin_clzll((W)e);
    for (U bit=(ONE<<top)>>1; bit; bit>>=1) {
        v=mont_mul(n,v,v);
        if (e&bit) v=mont_mul(n,v,base);
    }
    return mont_mul(n,v,1);
}

static U ref_mul(U a, U b, U p) {
    U v=0;
    for (; b; b>>=1) {
        if (b&1) { v+=a; if (v>=p) v-=p; }
        a+=a;
        if (a>=p) a-=p;
    }
    return v;
}

static U ref_pow(U a, U e, U p) {
    U v=1;
    for (;e;e>>=1) {
        if (e&1) v=ref_mul(v,a,p);
        a=ref_mul(a,a,p);
    }
    return v;
}

typedef struct { U p; W k; unsigned m, a; } Rung;
// Residues from the two families are disjoint modulo 3.
static unsigned modulus(unsigned r) {
    return r%3==2 ? 39 : 51;
}

static int valid(Rung x, unsigned r, U prev, int reprove) {
    if (x.p<=prev || x.p-prev>STEP || x.p>=ONE<<90 || x.p%modulus(r)!=r ||
        !x.m || x.m>=90 || !(x.k&1) || x.k!=((x.p-1)>>x.m) ||
        ((U)x.k<<x.m)+1!=x.p || x.a<2 || x.a>199) return 0;
    return x.k<(ONE<<x.m) && (!reprove || power(setup(x.p),x.a,(x.p-1)/2)==x.p-1);
}

enum { LIMIT=2000 };
static struct { W inv, bound, offset[46]; unsigned q; } sieve[LIMIT];
static unsigned count, residue[46];
static unsigned char square[200][200];
static void select_class(unsigned r) {
    unsigned q=modulus(r);
    for (unsigned m=1;m<=45;m++) {
        for (unsigned k=0;k<q;k++)
            if ((((U)k<<m)+1)%q==r) { residue[m]=k; break; }
    }
}

static void init(void) {
    for (unsigned q=3;q<=LIMIT;q+=2) {
        int prime=1;
        for (unsigned t=3;t*t<=q;t+=2) if (q%t==0) prime=0;
        if (!prime) continue;
        if (q<200) for (unsigned i=0;i<q;i++) square[q][i*i%q]=1;
        sieve[count].q=q;
        sieve[count].inv=inverse(q);
        sieve[count].bound=UINT64_MAX/q;
        W inv2m=1;
        for (unsigned m=1;m<=45;m++) {
            inv2m=inv2m*((q+1)/2)%q;
            sieve[count].offset[m]=inv2m*sieve[count].inv;
        }
        count++;
    }
}

static inline int composite(W k, unsigned m) {
    // q | (k + 2^-m) iff its product by q^-1 modulo 2^64
    // is <= floor((2^64-1)/q). k + 2^-m (mod q offset) fits.
    for (unsigned i=0;i<count;i++)
        if (k*sieve[i].inv+sieve[i].offset[m]<=sieve[i].bound) return 1;
    return 0;
}

static unsigned witness(U p) {
    // p = 1 mod 8. For primes 2 is a square and quadratic
    // reciprocity gives (q/p)=(p/q). Test the first nonsquare.
    for (unsigned i=0;sieve[i].q<=199;i++) {
        unsigned q=sieve[i].q;
        if (!square[q][p%q]) return power(setup(p),q,(p-1)/2)==p-1 ? q : 0;
    }
    return 0;
}

static Rung next(U prev,unsigned r) {
    U top=prev+STEP;
    unsigned q=modulus(r);
    unsigned m=45;
    while ((ONE<<(2*m-2))>=top) m--;
    // All higher exponents interleave on this same lattice.
    // Revisit the thinner bottom slice at a power-of-four boundary.
    for (U hi=top; hi>prev; m--) {
        U lo=ONE<<(2*m-2);
        if (lo<prev) lo=prev;
        W k=(hi-1)>>m;
        k-=(k+q-residue[m])%q;
        for (; ((U)k<<m)+1>lo; k-=q) {
            if (composite(k,m)) continue;
            U p=((U)k<<m)+1;
            unsigned a=witness(p);
            if (a) {
                unsigned z=__builtin_ctzll(k);
                return (Rung){p,k>>z,m+z,a};
            }
        }
        hi=lo;
    }
    fprintf(stderr,"no Proth proof r=%u q=%u prev=%s top=%s\n",r,q,DEC(prev),DEC(top));
    exit(1);
}

static void tests(int dump) {
    unsigned r=classes[0];
    select_class(r);
    U start=LO-WIDTH;
    Rung x=next(start,r), y=x;
    NEED(valid(x,r,start,1));
    y.k++; NEED(!valid(y,r,start,1));
    // 29 = 7*2^2 + 1 and 2^14 = -1 mod 29, but 7 >= 2^2.
    y=(Rung){29,7,2,2}; NEED(!valid(y,29,28,1));
    NEED(!valid(x,classes[2],start,1));
    NEED(!valid(x,r,x.p,1));
    NEED(!valid(x,r,x.p-STEP-1,1));
    NEED(valid(x,r,x.p-STEP,1));
    y=x; y.a=2; NEED(!valid(y,r,start,1));
    U seed=471;
    for (unsigned i=0;i<1024;i++) {
        r=classes[i%28];
        select_class(r);
        U prev=LO+(HI-STEP-LO)*i/1023;
        x=next(prev,r);
        NEED(valid(x,r,prev,1));
        NEED(ref_pow(x.a,(x.p-1)/2,x.p)==x.p-1);
        seed=seed*0x9e3779b97f4a7c15ULL+1;
        U p=i%2 ? x.p : ((ONE<<90)-1-(seed%1000000)*2);
        U a=i%4 ? seed%p : p-1, b=i%4 ? (seed*7)%p : p-1;
        Mont n=setup(p);
        U am=to_mont(n,a), bm=to_mont(n,b);
        NEED(am==ref_mul(a,n.one,p) && mont_mul(n,am,1)==a);
        NEED(mont_mul(n,mont_mul(n,am,bm),1)==ref_mul(a,b,p));
        NEED(power(n,199,(p-1)/2)==ref_pow(199,(p-1)/2,p));
        if (dump) printf("%s\t%s\t%u\t%"PRIu64"\t%u\n",DEC(prev),DEC(x.p),x.m,x.k,x.a);
    }
    fprintf(stderr,"PASS mutation tests, 28 classes, 1024 reference powers/products\n");
}

static void hash(SHA256_CTX *h,Rung x) {
    unsigned char data[64]={0};
    U fields[]={x.p,x.m,x.k,x.a};
    for (int i=0;i<4;i++) for (int j=0;j<16;j++)
        data[16*i+j]=fields[i]>>(8*j);
    NEED(SHA256_Update(h,data,sizeof data));
}

static void digest(SHA256_CTX h,char out[65]) {
    unsigned char bytes[32];
    NEED(SHA256_Final(bytes,&h));
    for (int i=0;i<32;i++) sprintf(out+2*i,"%02x",bytes[i]);
}

static void state(SHA256_CTX h,char out[65]) {
    NEED(!h.num);
    for (int i=0;i<8;i++) sprintf(out+8*i,"%08x",h.h[i]);
}

static void record(FILE *f,const char *s,int verify) {
    if (verify) {
        char buf[512];
        NEED(fgets(buf,sizeof buf,f) && !strcmp(buf,s));
    } else NEED(fputs(s,f)>=0 && !fflush(f));
}

static void finish(FILE *f,int verify) {
    if (verify) NEED(fgetc(f)==EOF && !ferror(f));
    NEED(!fclose(f));
}

static FILE *open_class(unsigned r,const char *suffix,int read_only) {
    char path[128];
    snprintf(path,sizeof path,"class_%u.%s",r,suffix);
    FILE *f=fopen(path,read_only?"r":"wx");
    if (!f) { perror(path); exit(1); }
    return f;
}

static void format_cp(char buf[512],W i,Rung x,SHA256_CTX h,SHA256_CTX seg) {
    char d[65],s[65],b[65];
    digest(h,d); state(h,s); digest(seg,b);
    sprintf(buf,"%"PRIu64"\t%s\t%u\t%"PRIu64"\t%u\t%s\t%s\t%s\n",
            i,DEC(x.p),x.m,x.k,x.a,d,s,b);
}

static void segment(unsigned r,W start) {
    FILE *f=open_class(r,"checkpoints.tsv",1);
    char line[512],p[40],d[65],s[65],buf[512];
    W i;
    Rung x;
    do {
        NEED(fgets(line,sizeof line,f));
        NEED(sscanf(line,"%"SCNu64" %39s %u %"SCNu64" %u %64s %64s",
                    &i,p,&x.m,&x.k,&x.a,d,s)==7);
    } while (i<start);
    NEED(i==start && strlen(s)==64 && i<1000000000);
    x.p=number(p);
    NEED(x.m<90 && valid(x,r,x.p-1,1));
    SHA256_CTX h,seg;
    NEED(SHA256_Init(&h) && SHA256_Init(&seg));
    for (unsigned j=0;j<8;j++) NEED(sscanf(s+8*j,"%8x",&h.h[j])==1);
    h.Nl=(i+1)*512; h.Nh=((i+1)*512)>>32;
    digest(h,buf); NEED(!strcmp(d,buf));
    W end;
    NEED(fgets(line,sizeof line,f) && sscanf(line,"%"SCNu64,&end)==1);
    NEED(end>i && end-i<=1000000);
    while (i<end) {
        U prev=x.p;
        x=next(prev,r);
        NEED(valid(x,r,prev,0));
        hash(&h,x); hash(&seg,x); i++;
    }
    format_cp(buf,i,x,h,seg);
    NEED(!strcmp(buf,line));
    fclose(f);
    printf("PASS r=%u segment %"PRIu64"..%"PRIu64"\n",r,start,end);
}

static void run(unsigned r,int verify,int seconds,W limit) {
    FILE *cp=open_class(r,"checkpoints.tsv",verify);
    FILE *ex=open_class(r,"exceptions.tsv",verify);
    SHA256_CTX h,seg;
    NEED(SHA256_Init(&h) && SHA256_Init(&seg));
    U prev=seconds ? HI-HI/10 : LO-WIDTH;
    U first=0,base=prev;
    W smallest=STEP,largest=0,exceptions=0;
    W stride=limit ? limit/5 : 1000000;
    double begin=now();
    for (W i=0;;i++) {
        Rung x=next(prev,r);
        NEED(valid(x,r,prev,verify));
        char buf[512];
        if (!i) {
            first=x.p;
            NEED(first>base && first<=base+STEP);
        } else {
            W gap=x.p-prev;
            if (smallest>gap) smallest=gap;
            if (largest<gap) largest=gap;
        }
        hash(&h,x); hash(&seg,x);
        prev=x.p;
        int done=prev>=HI || (limit && i+1==limit) ||
                 (seconds && !(i%4096) && now()-begin>=seconds);
        if (i%stride==0 || (seconds && i==1000) || done) {
            format_cp(buf,i,x,h,seg);
            record(cp,buf,verify);
            NEED(SHA256_Init(&seg));
            double elapsed=now()-begin;
            printf("r=%u count=%"PRIu64" p=%s elapsed=%.6f rate=%.6f exceptions=%"PRIu64" %s\n",
                   r,i+1,DEC(prev),elapsed,(i+1)/elapsed,exceptions,done?"finished":"running");
            NEED(!fflush(stdout));
        }
        if (done) {
            char d[65];
            digest(h,d);
            sprintf(buf,"%u\t%s\t%s\t%"PRIu64"\t%"PRIu64"\t%"PRIu64"\t%"PRIu64"\t%s\n",
                    r,DEC(first),DEC(prev),i+1,smallest,largest,exceptions,d);
            finish(ex,verify); finish(cp,verify);
            FILE *summary=open_class(r,"summary",verify);
            record(summary,buf,verify);
            finish(summary,verify);
            return;
        }
    }
}

int main(int argc,char **argv) {
    NEED(argc>=2);
    if (argc==2) {
        NEED(!strcmp(argv[1],"--samples") || !strcmp(argv[1],"--self-test"));
        init(); tests(!strcmp(argv[1],"--samples")); return 0;
    }
    U arg=number(argv[2]);
    unsigned r=0;
    for (unsigned i=0;i<28;i++) if (classes[i]==arg) r=classes[i];
    NEED(r);
    init();
    select_class(r);
    if (argc==4 && !strcmp(argv[1],"--segment")) {
        U start=number(argv[3]);
        NEED(start<1000000000);
        segment(r,start);
    } else {
        NEED(argc==3);
        if (!strcmp(argv[1],"--run")) run(r,0,0,0);
        else if (!strcmp(argv[1],"--verify-self")) run(r,1,0,0);
        else if (!strcmp(argv[1],"--calibrate")) run(r,0,30,0);
        else if (!strcmp(argv[1],"--small")) run(r,0,0,100);
        else if (!strcmp(argv[1],"--verify-small")) run(r,1,0,100);
        else { fprintf(stderr,"unknown mode\n"); return 1; }
    }
    return 0;
}
