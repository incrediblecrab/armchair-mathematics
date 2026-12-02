```python
from ctypes import CDLL, POINTER, c_int, c_uint32
from math import comb, factorial, isqrt
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import integer_nthroot, prevprime

def core(n):
    Q = 1 << 64
    c = isqrt(4*n*Q**2)
    h = int(integer_nthroot(n*Q**6, 6)[0])
    ceil = lambda x: -((-x)//Q)
    lo, hi = ceil(Q//2+c-5*(h+1)), (Q//2+c+6*h)//Q
    assert lo == ceil(Q//2+c+1-5*h) and hi == (Q//2+c+1+6*(h+1))//Q
    return lo, hi

# Bornemann (35) in F_p, without factorial scaling inside the convolutions:
# c[j] = 4^j a_j, f[j] = U_l(j)/(j!)^2.
source = r"""
#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;

static inline u64 dot(const u32 *x, const u32 *y, int len) {
    u64 sum = 0;
    for (int i=0; i<len; ++i) sum += (u64)x[i]*y[i];
    return sum;
}

void solve(u32 p, int l, int N, int nt, const u32 *targets, u32 *out) {
    u32 inv[N+l+2], fac[N+1], ifac[N+1];
    u32 c[N+1], x[N+1], yr[N+1], fr[N+1];
    int L=l+1;
    inv[1]=1;
    for (int i=2; i<=N+l+1; ++i)
        inv[i]=p-(u64)(p/i)*inv[p%i]%p;
    fac[0]=ifac[0]=1;
    for (int i=1; i<=N; ++i) {
        fac[i]=(u64)fac[i-1]*i%p;
        ifac[i]=(u64)ifac[i-1]*inv[i]%p;
    }
    for (int j=0; j<=N; ++j) {
        if (j<L) {
            fr[N-j]=ifac[j];
            continue;
        }
        if (j==L) c[j]=(u64)ifac[l]*ifac[L]%p;
        else {
            u64 s=0;
            if (j>=2*L) s=dot(x+L, yr+N-j+L, j-2*L+1);
            u64 num=(2*(s%p)+p-(u64)(4*j-6)*c[j-1]%p)%p;
            u64 deninv=(u64)inv[j]*inv[j-1-l]%p*inv[j-1+l]%p;
            c[j]=num*deninv%p;
        }
        x[j]=(u64)j*c[j]%p;
        yr[N-j]=(u64)(3*j-2)*c[j]%p;
        u64 s=dot(c+L, fr+N-j+L, j-L+1);
        fr[N-j]=((u64)p+fr[N-j+1]-s%p)*inv[j]%p;
    }
    for (int t=0; t<nt; ++t) {
        int n=targets[t];
        out[t]=(u64)fr[N-n]*fac[n]%p*fac[n]%p;
    }
}
"""

def analyze(n, U):
    lo, hi = core(n)
    first = start = lo-6
    original = [U[k]-U[k-1] for k in range(first,hi+7)]
    assert all(0 < u <= factorial(n) for u in U.values()) and min(original)>0
    a = original
    print("n, core:", n, (lo,hi), flush=True)
    for s in range(1,7):
        bb = [b*b for b in a[1:-1]]
        ac = [x*z for x,z in zip(a,a[2:])]
        a = [v-w for v,w in zip(bb,ac)]
        start += 1
        worst = lo-start
        for i in range(worst+1,hi-start+1):
            if ac[i]*bb[worst] > ac[worst]*bb[i]:
                worst = i
        k = start+worst
        neg = [start+i for i,v in enumerate(a) if v<0]
        zeros = [start+i for i,v in enumerate(a) if v==0]
        print("s, weakest k, t, floor(10^9 AC/B^2), negative sites, zeros:",
              s,k,round((k-.5-2*n**.5)/n**(1/6),6),
              10**9*ac[worst]//bb[worst] if bb[worst] else "zero denominator",
              neg,zeros,flush=True)
        if neg:
            k = next((j for j in neg if lo<=j<=hi),neg[0])
            w = original[k-s-first:k+s+1-first]
            for _ in range(s-1):
                w = [y*y-x*z for x,y,z in zip(w,w[1:],w[2:])]
            A,B,C = w
            assert A*C-B*B == -a[k-start] > 0
            e = max(0,(A*C-B*B).bit_length()-2)
            print("Certificate: n,k,s, first and last input k; e, B^2//2^e, AC//2^e:",
                  n,k,s,k-s,k+s,e,B*B>>e,A*C>>e,flush=True)

ns = (576,588,961,976)
bounds = {n:(core(n)[0]-7,core(n)[1]+6) for n in ns}
F = {n:factorial(n) for n in ns}
U = {n:dict.fromkeys(range(a,b+1),0) for n,(a,b) in bounds.items()}
t0 = monotonic()
with TemporaryDirectory() as td:
    src, lib = Path(td)/"series.c", Path(td)/"series.so"
    src.write_text(source)
    cc = which("cc") or which("gcc") or which("clang")
    if not cc:
        raise RuntimeError("No C compiler available for modular convolutions")
    run([cc,"-std=c99","-O3","-march=native","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
    dll = CDLL(str(lib))
    solve = dll.solve
    solve.argtypes = [c_uint32,c_int,c_int,c_int,POINTER(c_uint32),POINTER(c_uint32)]
    solve.restype = None

    def residues(p,l,targets):
        arr = c_uint32*len(targets)
        out = arr()
        solve(p,l,max(targets),len(targets),arr(*targets),out)
        return list(out)

    # Every uint64 dot product is bounded by N*(p-1)^2 < 2^63.
    P = 1 << 26
    assert max(ns)*P**2 < 1<<63
    p = int(prevprime(P))
    check = [residues(p,l,(10,))[0] for l in range(1,11)]
    assert [b-a for a,b in zip([0]+check,check)] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
    assert residues(p,2,ns) == [comb(2*n,n)//(n+1)%p for n in ns]
    print("Modular recurrence verified; core windows:",{n:core(n) for n in ns},flush=True)

    M, active, primes = 1, list(ns), 0
    while active:
        invM = pow(M,-1,p)
        for l in sorted(set().union(*(U[n].keys() for n in active))):
            targets = [n for n in active if l in U[n]]
            for n,r in zip(targets,residues(p,l,targets)):
                v = U[n][l]
                U[n][l] = v + M*((r-v)*invM%p)
        M *= p
        primes += 1
        for n in active[:]:
            if M>F[n]:
                # Counts lie in [0,n!], so these CRT representatives are exact.
                q = int(prevprime(p))
                assert all(residues(q,l,(n,))[0] == v%q for l,v in U[n].items())
                analyze(n,U[n])
                active.remove(n)
        if primes%50==0:
            print("CRT primes, seconds:",primes,round(monotonic()-t0,1),flush=True)
        p = int(prevprime(p))
    print("Finished; CRT primes, seconds:",primes,round(monotonic()-t0,1))
```
