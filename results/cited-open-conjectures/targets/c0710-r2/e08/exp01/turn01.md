```python
import math
import os
import shutil
import subprocess
import tempfile
import time

# Compile the integer enumeration kernel locally; no external data or packages.
src = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using U = uint64_t;
using I = __int128_t;

struct Bits { U a[3]{}; };
template<int M> struct Sieve {
    Bits table[M][M];
    void init(int H) {
        bool qr[M]{};
        for (int r=0;r<M;r++) qr[r*r%M]=true;
        for (int d=0;d<M;d++) for (int r=0;r<M;r++) {
            Bits s{};
            int x=((r*r-H*d)%M+M)%M;
            for (int j=0;j<=2*H;j++) {
                if (qr[x]) s.a[j/64] |= U(1)<<(j%64);
                x+=d; if (x>=M) x-=M;
            }
            table[d][r]=s;
        }
    }
    void apply(Bits &s,U q,U u) const {
        const Bits &t=table[q%M][u%M];
        for (int j=0;j<3;j++) s.a[j]&=t.a[j];
    }
};
Sieve<64> s64; Sieve<63> s63; Sieve<65> s65; Sieve<11> s11;
Sieve<17> s17; Sieve<19> s19; Sieve<23> s23; Sieve<29> s29; Sieve<31> s31;

int H,K,best=0,beststart=0;
U bestq=0,bestu=0;
U capped=0,width_ok=0,sum_ok=0,zm=0,seed_steps=0,seeds=0,winners=0;
struct Option { U w,f,bit; };
std::vector<Option> options;
U w[7];

bool square(I n) {
    if (n<0) return false;
    U x=U(std::sqrt(double(n)));
    while (I(x)*x>n) --x;
    while (I(x+1)*(x+1)<=n) ++x;
    return I(x)*x==n;
}

void check_seed(U q,U u,int g) {
    ++seeds;
    // A window containing indices 0 and g can use exactly this union
    // of offsets: [g-H,H]. The modular masks only remove nonsquares.
    Bits s=s64.table[q%64][u%64];
    s63.apply(s,q,u); s65.apply(s,q,u); s11.apply(s,q,u);
    s17.apply(s,q,u); s19.apply(s,q,u); s23.apply(s,q,u);
    s29.apply(s,q,u); s31.apply(s,q,u);
    int upper=0;
    for (int i=0;i<3;i++) {
        int trim=g-64*i;
        if (trim>=64) s.a[i]=0;
        else if (trim>0) s.a[i]&=(~U(0)<<trim);
        upper+=__builtin_popcountll(s.a[i]);
    }
    if (upper<=best && upper<K) return;
    int hits[140],n=0,left=0,local=0;
    for (int i=0;i<3;i++) {
        U mask=s.a[i];
        while (mask) {
            int j=64*i+__builtin_ctzll(mask)-H;
            mask&=mask-1;
            if (j!=0 && j!=g && !square(I(u)*u+I(j)*q)) continue;
            hits[n++]=j;
            while (j-hits[left]>H) ++left;
            int count=n-left;
            local=std::max(local,count);
            if (count>best) {
                best=count; bestq=q; bestu=u;
                beststart=std::min(0,hits[left]);
            }
        }
    }
    if (local>=K) ++winners;
}

void step(U q,U P,U b) {
    ++capped;
    // L is a lower bound for the full winning root-window width:
    // triple agreement, the six-heaviest argument, and four roots
    // agreeing on the two heaviest labels, respectively.
    U L=b*std::max({w[0]*w[1]*w[2], w[0]*w[3]*w[4]*w[5],
                    w[0]*w[1]*w[5]*w[6],
                    U((K-1)/4)*w[0]*w[1], U((K-1)/2)*w[0], U(K-1)});
    U Hq=U(H)*q;
    if (I(L)*L>Hq) return;
    ++width_ok;
    // If the actual width is t, 2*vmax <= Hq/t+t.
    // This is decreasing for L <= t <= sqrt(Hq).
    U Smax=Hq/L+L;
    if (b*(P/(w[1]*w[2]))>=Smax) return;
    ++sum_ok;
    U mcap=2*Hq/(b*b*w[0]*P);
    U before=seeds;
    for (int i=1;i<7;i++) for (int j=i+1;j<7;j++) {
        U base=b*(P/(w[i]*w[j]));
        U lim=std::min(mcap,(Smax-1)/base);
        for (U m=1;m<=lim;m++) {
            U z=m*base;
            ++zm;
            U d=std::gcd(z,q), gu=z/d, hu=q/d;
            // g=k*gu and h=g*q/z=k*hu; z+h is twice the larger root.
            U end=std::min(U(H)/gu,(Smax-z)/hu);
            for (U k=1;k<=end;k++) {
                U h=k*hu;
                if ((z^h)&1) continue;
                U u=(z>=h ? z-h : h-z)/2;
                if (std::gcd(u,q)!=1) continue;
                check_seed(q,u,int(k*gu));
            }
        }
    }
    if (seeds!=before) ++seed_steps;
}

void enumerate(int pos,int n,U used,U q,U P,U b) {
    if (n==7) { step(q,P,b); return; }
    for (int i=pos;i+7-n<=int(options.size());i++) {
        auto x=options[i];
        if (used&x.bit) continue;
        w[n]=x.w;
        enumerate(i+1,n+1,used|x.bit,q*x.f,P*x.w,x.bit==1 ? 2 : b);
    }
}

int main(int argc,char** argv) {
    H=std::atoi(argv[1]); K=(H==56 ? 13 : 14);
    U cap=2*H;
    for (U f=2;std::max(U(1),f/4)<=cap;f*=2)
        options.push_back({std::max(U(1),f/4),f,1});
    int id=0;
    for (U p=3;p<=cap;p+=2) {
        bool prime=true;
        for (U d=3;d*d<=p;d+=2) if (p%d==0) {prime=false; break;}
        if (!prime) continue;
        U bit=U(1)<<++id;
        for (U f=p;f<=cap;f*=p) options.push_back({f,f,bit});
    }
    std::sort(options.begin(),options.end(),[](Option x,Option y){
        return x.w!=y.w ? x.w>y.w : x.f>y.f;
    });
    s64.init(H); s63.init(H); s65.init(H); s11.init(H); s17.init(H);
    s19.init(H); s23.init(H); s29.init(H); s31.init(H);
    enumerate(0,0,0,1,1,1);
    std::cout<<capped<<" "<<width_ok<<" "<<sum_ok<<" "<<zm<<" "
             <<seed_steps<<" "<<seeds<<" "<<winners<<" "
             <<best<<" "<<bestq<<" "<<bestu<<" "<<beststart<<"\n";
}
"""

cc = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if not cc:
    print("No local C++ compiler; use a NumPy enumeration in the next run.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, "seven")
        subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                        "-", "-o", exe], input=src, text=True, check=True)
        for H, K in ((56, 13), (69, 14)):
            t = time.monotonic()
            vals = list(map(int, subprocess.check_output([exe, str(H)], text=True).split()))
            capped, width_ok, sum_ok, zm, seed_steps, seeds, wins, best, q, u, start = vals
            a = u*u + start*q
            indices = [i for i in range(H+1)
                       if a+i*q >= 0 and math.isqrt(a+i*q)**2 == a+i*q]
            benchmark = [i for i in range(H+1) if math.isqrt(1+24*i)**2 == 1+24*i]
            assert q and math.gcd(a,q) == 1 and len(indices) == best
            assert bool(wins) == (best >= K)
            print(dict(H=H, target=K, capped_steps=capped, pass_width=width_ok,
                       pass_minimum_sum_bound=sum_ok, B_m_cases=zm,
                       steps_with_primitive_seed=seed_steps,
                       primitive_seed_occurrences=seeds, winning_seed_occurrences=wins,
                       max_in_searched_seed_windows=best, witness=(a,q),
                       indices=indices, benchmark_indices=benchmark,
                       seconds=round(time.monotonic()-t, 2)), flush=True)
```
