#pragma once
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

using U = __uint128_t;
using W = std::uint64_t;
constexpr U low = U(415)*1000000000000000000ULL;
constexpr U high = U(1000000000)*1000000000000000000ULL;
constexpr W width = 4000000000000000000ULL, step = width-20000;
constexpr unsigned residues[] = {
#include "residues.inc"
};
static_assert(std::size(residues)==28 && high+step < U(1)<<90);

inline void require(bool test, const char *why) {
    if (!test) throw std::runtime_error(why);
}

inline std::string decimal(U n) {
    std::string s;
    do { s += char('0' + n%10); } while ((n/=10));
    return {s.rbegin(),s.rend()};
}

struct Rung {
    U p;
    unsigned m;
    W k;
    unsigned a;
    std::string fields() const {
        return decimal(p)+"\t"+decimal(m)+"\t"+decimal(k)+"\t"+decimal(a);
    }
    std::array<unsigned char,64> bytes() const {
        std::array<unsigned char,64> b{};
        int offset=0;
        for (U v : {p,U(m),U(k),U(a)}) {
            for (int j=0; j<16; ++j) b[offset++] = v>>(8*j);
        }
        return b;
    }
};

// R=2^128, B=2^64. All candidates are 1 mod 2^35, so
// (p-2)*p = -1 mod B. Cancel two low words in succession.
// x < 398p < 2^99. After cancelling word zero, the middle sum
// (including both cross terms) is < 2^102. No wide sum overflows.
// The result is (x^2 + q*p)/R for 0 <= q < R, hence < 2p.
// W products in the q calculation wrap modulo B.
inline U mont_square(U x, U p) {
    const W l=x, h=x>>64, u=p, v=p>>64;
    const U t=U(l)*l;
    W q=W(t)*(u-2);
    const U s=(t>>64)+((U(q)*u)>>64)+(W(t)!=0)+U(q)*v+U(l)*(2*h);
    q=W(s)*(u-2);
    return (s>>64)+((U(q)*u)>>64)+(W(s)!=0)+U(q)*v+U(h)*h;
}

// Multiply by a small base directly in Montgomery space, reducing
// at the following square. The final exponent bit is always zero.
inline bool proves(const Rung &x) {
    const U one=(-x.p)%x.p;
    U y=one*x.a;
    for (int i=int(std::bit_width(x.k))-2; i>=0; --i) {
        y=mont_square(y,x.p);
        if ((x.k>>i)&1) y*=x.a;
    }
    for (unsigned i=1; i<x.m; ++i) y=mont_square(y,x.p);
    return y==x.p-one || y==2*x.p-one;
}

struct Search {
    const unsigned r, mod;
    struct Divisor { W inverse, offset, limit; };
    std::array<std::vector<Divisor>,46> filters;
    std::array<unsigned,46> start{};
    std::vector<unsigned> bases;
    bool square[200][200]{};

    explicit Search(unsigned residue) : r(residue), mod(r%3==2 ? 39 : 51) {
        for (unsigned m=35; m<=45; ++m)
            while (((U(start[m])<<m)+1)%mod!=r) ++start[m];
        for (unsigned q=3; q<=2000; q+=2) {
            unsigned i=3;
            while (i*i<=q && q%i) i+=2;
            if (i*i<=q) continue;
            if (q<=199) {
                bases.push_back(q);
                for (i=1; i<q; ++i) square[q][i*i%q]=true;
            }
            W inv=q, offset=1;
            for (int j=0; j<5; ++j) inv*=2-q*inv;
            for (unsigned m=1; m<=45; ++m) {
                offset=offset*((q+1)/2)%q;
                if (m>=35) filters[m].push_back({inv,offset*inv,UINT64_MAX/q});
            }
        }
    }

    bool valid(U prev, const Rung &x) const {
        return prev >= low-width && x.p>prev && x.p-prev<=step && x.p<high+step
            && x.p%mod==r && x.m>=35 && x.m<90 && (x.k&1)
            && x.k<(U(1)<<x.m) && x.k==((x.p-1)>>x.m) && (U(x.k)<<x.m)+1==x.p
            && x.a>=2 && x.a<=199 && proves(x);
    }

    Rung next(U prev) const {
        require(prev>=low-width && prev<high,"outside search domain");
        U top=prev+step;
        // Split at powers of four. In (4^(m-1),4^m] every eligible
        // p has 2^m | p-1. Higher exponents interleave on this grid.
        for (unsigned m=45; m>=35; --m) {
            U bottom=U(1)<<(2*m-2);
            if (top<=bottom) continue;
            if (bottom<prev) bottom=prev;
            W t=(top-1)>>m;
            t-=(t+mod-start[m])%mod;
            for (; (U(t)<<m)+1>bottom; t-=mod) {
                // q divides t*2^m+1 iff t+(2^-m mod q) is a
                // multiple of q. Its product by q^-1 modulo B
                // then lies in [0,floor((B-1)/q)] and conversely.
                bool skip=false;
                for (const auto &f : filters[m]) {
                    if (t*f.inverse+f.offset<=f.limit) { skip=true; break; }
                }
                if (skip) continue;
                U p=(U(t)<<m)+1;
                // For prime p=1 mod 8, 2 is a square. By reciprocity
                // the first nonsquare base q has p mod q nonsquare.
                for (unsigned a : bases) {
                    if (square[a][p%a]) continue;
                    unsigned z=std::countr_zero(t);
                    Rung x{p,m+z,t>>z,a};
                    if (valid(prev,x)) return x;
                    break;
                }
            }
            if (bottom==prev) break;
            top=bottom;
        }
        throw std::runtime_error("no rung above "+decimal(prev));
    }
};
