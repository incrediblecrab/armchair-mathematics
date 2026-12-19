```python
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import numpy as np
from sympy import integer_nthroot

# Close consecutive denominator ranges, not just selected factorizations.
# Turn 4 covers k <= K, turn 7 covers d <= 64, and turn 8 covers q
# divisible by some t in [513,8191]. Search the remaining intersection.
start = monotonic()
Q0, Q, K = 2**18, 2**21, 2**23

def iroot(n, s):
    return int(integer_nthroot(n, s)[0])

def limit(q):
    return iroot((3**5*q**20 - 1)//K**8, 15)

L = limit(Q)
spf = list(range(L+1))
for r in range(2, isqrt(L)+1):
    if spf[r] == r:
        for j in range(r*r, L+1, r):
            if spf[j] == j:
                spf[j] = r
fac = np.array(spf, dtype=np.uint32)
scale = np.array([iroot(d**3, 8) for d in range(L+1)], dtype=np.uint64)
roots = np.zeros(L+1, dtype=np.uint64)
shoup = np.zeros(isqrt(L)+2, dtype=np.uint64)
phi = list(range(Q+1))
for r in range(2,Q+1):
    if phi[r] == r:
        for j in range(r,Q+1,r):
            phi[j] -= phi[j]//r
covered = bytearray(Q+1)
for t in range(513,8192,2):
    covered[t::t] = b"\1"*(Q//t)

# Exact fixed-modulus products. Use native acceleration if available;
# the fallback computes exactly the same least roots with Python integers.
src = r"""
#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;
typedef __uint128_t u128;

static inline u64 mont(u64 a, u64 b, u64 m, u64 neginv) {
    u128 v = (u128)a*b;
    u64 t = (u64)v*neginv;
    u64 z = (u64)((v+(u128)t*m)>>64);
    return z>=m ? z-m : z;
}

void fill(u32 q, u32 n, u64 e, const u32 *spf, u64 *root, u64 *s) {
    u64 m = (u64)q*q, inv = 1;
    for (int i=0;i<6;i++) inv *= 2-m*inv;
    u64 neginv = 0-inv, one = ((u128)1<<64)%m;
    root[1]=1;
    for (u32 d=2;d<=n;d++) {
        u32 r=spf[d];
        u64 x;
        if (d==r) {
            x=0;
            if (q%d) {
                u64 b=(d*one)%m, a=one;
                for (u64 h=e;h;h>>=1) {
                    if (h&1) a=mont(a,b,m,neginv);
                    b=mont(b,b,m,neginv);
                }
                x=mont(a,1,m,neginv);
            }
            if ((u64)d*d<=n) s[d]=((u128)x<<64)/m;
        } else {
            u64 v=root[d/r], h=(u64)(((u128)s[r]*v)>>64);
            /* The true residual is in [0,2m); unsigned wrap is exact. */
            x=root[r]*v-h*m;
            if (x>=m) x-=m;
        }
        root[d]=x;
    }
}
"""

def addr(a):
    return ct.c_void_p(a.ctypes.data)

def run(fill):
    admissible = old = new = units = short = lifted = retained = 0
    best = None
    last = Q0
    def progress():
        print("complete through q =", last,
              "[admissible,already covered,new q,new unit defects d>=65,"
              " short coprime roots,q^5 lifts with k>K,R>=1/3]:",
              [admissible,old,new,units,short,lifted,retained],
              "best eligible lift:",best,
              "elapsed:",round(monotonic()-start,1),flush=True)

    for q in range(Q0+1,Q+1,2):
        if monotonic()-start > 255:
            break
        if q%5 and phi[q]%5:
            admissible += 1
            if covered[q]:
                old += 1
            else:
                new += 1
                n, m = limit(q), q*q
                e = pow(5,-1,q*phi[q])
                fill(q,n,e)
                if new<=3 or new%2048==0:
                    for d in (1,2,64,65,n//2,n-1,n):
                        expected = pow(d,e,m) if gcd(d,q)==1 else 0
                        assert int(roots[d])==expected
                z = roots[65:n+1]
                units += int(np.count_nonzero(z))
                # R>=1/3 implies d^3*p^8 < 6*q^12, so p<q^2 and
                # 3*p*floor(d^(3/8)) < 4*q*(isqrt(q)+1).
                # k>K also gives p>24q. Array products fit in 64 bits.
                ii = np.flatnonzero((z>24*q) &
                                    (3*z*scale[65:n+1] < 4*q*(isqrt(q)+1)))
                for off in ii.tolist():
                    p, d = int(z[off]), off+65
                    if gcd(p,d)!=1:
                        continue
                    short += 1
                    U = p**5-d
                    k, rem = divmod(U,q**5)
                    if rem or k<=K or integer_nthroot(k,5)[1]:
                        continue
                    lifted += 1
                    P = d*p*k*q
                    R = Fraction(U*U,P**3)
                    assert R==Fraction(q**12,(d*p)**3*U) and gcd(p,k*q)==1
                    row = (R,q,d,p,k)
                    if best is None or row>best:
                        best=row
                    if 3*R>=1:
                        retained += 1
                        assert (2*p*q-1)**5 < k*(2*q*q)**5
                        print("R>=1/3 (R,q,d,p,k),M,P,M^2,P^3:",
                              row,U,P,U*U,P**3,flush=True)
        last = q+1
        if last%2**17==0:
            progress()
    progress()

with TemporaryDirectory() as td:
    cc = shutil.which("cc") or shutil.which("gcc")
    lib = None
    if cc:
        so = str(Path(td)/"rootkernel.so")
        proc = subprocess.run([cc,"-O3","-shared","-fPIC","-x","c","-","-o",so],
                              input=src,text=True,capture_output=True)
        if proc.returncode==0:
            lib = ct.CDLL(so)
        else:
            print("native build unavailable:",proc.stderr[:300],flush=True)
    if lib is not None:
        kernel = lib.fill
        kernel.restype = None
        kernel.argtypes = [ct.c_uint32,ct.c_uint32,ct.c_uint64]+[ct.c_void_p]*3
        args = (addr(fac),addr(roots),addr(shoup))
        def fill(q,n,e):
            kernel(q,n,e,*args)
    else:
        def fill(q,n,e):
            m = q*q
            a = [0,1]+[0]*(n-1)
            for d in range(2,n+1):
                r = spf[d]
                a[d] = ((pow(d,e,m) if q%d else 0) if r==d
                        else a[r]*a[d//r]%m)
            roots[:n+1] = a
    assert 3*Q**2*int(scale[-1]) < 2**64 and L*Q**2 < 2**64
    print("backend:", "native" if lib is not None else "Python",
          "target q:", Q, "maximum d:", L, flush=True)
    run(fill)
```
