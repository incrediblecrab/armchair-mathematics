```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
from math import gcd
from time import monotonic

K, Q0, Q = 2**20, 2**16, 2**17
source = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
using I = int64_t;
using U = uint64_t;
using W = __uint128_t;

static inline int addmod(int a, int b, int q) {
    int c = a+b;
    return c >= q ? c-q : c;
}

static I inverse(I a, I m) {
    I u=m, v=a%m, x=0, y=1;
    while (v) {
        I h=u/v, rem=u-h*v, z=x-h*y;
        u=v; v=rem; x=y; y=z;
    }
    if (u != 1) std::abort();
    return x;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int lo=std::atoi(argv[1]), hi=std::atoi(argv[2]);
    I centered=0, units=0, lifts=0, sized=0, q3pass=0;
    int B=0;
    for (int q=lo; q<=hi; ++q) {
        U q2=U(q)*q, q3=q2*q;
        W q4=W(q2)*q2;
        // B is the largest D with D^15 K^8 < q^20.
        while ((W(B+1)*(B+1)*(B+1) << 32) < q4) ++B;
        if (!B) continue;
        if (2*B >= q) std::abort();
        int g=(q%5==0 ? 5 : 1), m=q/g;

        auto check = [&](U p, int d) {
            // k>K and |d|<q/2 imply p>16q. A hit also has
            // (p/q)^8 < 2q^4 <= 2^69 < 512^8.
            if (p <= 16ULL*q || p >= 512ULL*q) return;
            ++sized;
            U z=p*p%q3;
            z=W(z)*z%q3;
            z=W(z)*p%q3;
            if (z != (d>0 ? U(d) : q3-U(-d))) return;
            ++q3pass;
            std::printf("L %llu %d %d\n",(unsigned long long)p,q,d);
        };

        // Forward differences of r^5 at r=1. Pair r with -r:
        // p -> q^2-p negates the defect modulo q^2.
        int v=1, a=31%q, b=180%q, c=390%q, e=360%q, f=120%q;
        for (int r=1; r<=(q-1)/2; ++r) {
            int d=(2*v>q ? v-q : v);
            if (d && std::abs(d)<=B) {
                centered+=2;
                if (std::gcd(std::abs(d),q)==1) {
                    units+=2;
                    U r2=U(r)*r, r4=r2*r2;
                    I x=W(r4)*r%q2;
                    I delta=I(d)-x;
                    if (delta%q) std::abort();
                    I h=delta/q;
                    if (h%g==0) {
                        I coeff=5*I(r4%q);
                        I t0=(inverse(coeff/g,m)*(h/g))%m;
                        if (t0<0) t0+=m;
                        for (I t=t0;t<q;t+=m) {
                            U p=U(t)*q+r;
                            lifts+=2;
                            check(p,d);
                            check(q2-p,-d);
                        }
                    }
                }
            }
            v=addmod(v,a,q); a=addmod(a,b,q); b=addmod(b,c,q);
            c=addmod(c,e,q); e=addmod(e,f,q);
        }
    }
    std::printf("S %lld %lld %lld %lld %lld\n",(long long)centered,
                (long long)units,(long long)lifts,(long long)sized,(long long)q3pass);
}
"""

def floor_root5(k):
    lo, hi = 0, 1 << ((k.bit_length()+4)//5)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**5 <= k:
            lo = m
        else:
            hi = m
    return lo

start = monotonic()
totals = [0]*8
print("Large-k counts: centered residues, unit residues, q^2 lifts, size survivors,"
      " q^3 survivors, q^5 integral, eligible integral, hits", flush=True)
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"sweep")
    run([which("c++") or "g++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
        input=source, text=True, check=True)
    lo = 2
    for hi in [32768, Q0, 81920, 98304, 114688, Q]:
        out = run([exe, str(lo), str(hi)], capture_output=True, text=True, check=True)
        rows = out.stdout.splitlines()
        assert rows[-1].startswith("S ")
        counts = list(map(int, rows[-1].split()[1:])) + [0,0,0]
        assert counts[4] == len(rows)-1
        for line in rows[:-1]:
            tag, p, q, d = line.split()
            p, q, d = int(p), int(q), int(d)
            A = p**5
            assert tag=="L" and gcd(p,q)==1 and (A-d)%q**3==0
            k, rem = divmod(A-d, q**5)
            if rem:
                continue
            counts[5] += 1
            if k<=K or gcd(p,k)!=1 or floor_root5(k)**5==k:
                continue
            counts[6] += 1
            U = k*q**5
            P = abs(d)*p*k*q
            M = min(A,U)
            if M*M > P**3:
                counts[7] += 1
                # Both p and q*k^(1/5) exceed 16q. Factoring their
                # fifth-power difference gives Legendre's criterion.
                assert 2*q*abs(d) < 5*(16*q)**4
                print("HIT (s,k,p,q,d,A,U,P,M²,P³):",
                      (5,k,p,q,d,A,U,P,M*M,P**3), flush=True)
        totals = [x+y for x,y in zip(totals,counts)]
        print("q", (lo,hi), counts, "cumulative", totals,
              "last fully exhausted q",hi,"seconds",round(monotonic()-start,2),flush=True)
        lo = hi+1
```
