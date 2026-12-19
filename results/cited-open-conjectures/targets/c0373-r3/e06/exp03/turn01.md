```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
from sympy import prevprime

t, K = 3, 150
n = t**6
center = 2*t**3

# D_k(x) = sum_m u_k(m) x^m/(m!)^2. In the Toda numerator,
# pairing i+h=m+1 with h+i=m+1 gives (h-i)^2 d_i d_h for i<h.
# Compute each truncated determinant modulo primes, then lift using u_k(n)<=n!.
src = r"""
#include <stdint.h>
void cdf(int n, int K, int p, int32_t *out) {
    int M = n+K-1, cap = M+2;
    int32_t v[3][cap], inv[cap], fi[cap], rev[cap], e[cap], re[cap], rp[cap];
    int32_t *prev=v[0], *cur=v[1], *next=v[2];
    inv[1]=1; fi[0]=1; cur[0]=1;
    int64_t fact=1;
    for(int i=0;i<cap;i++) prev[i]=(i==0);
    for(int i=1;i<=M;i++) {
        if(i>1) inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;
        fi[i]=(int64_t)fi[i-1]*inv[i]%p;
        cur[i]=(int64_t)fi[i]*fi[i]%p;
        if(i<=n) fact=fact*i%p;
    }
    int64_t scale=fact*fact%p;
    for(int k=1;k<=K;k++,M--) {
        out[k-1]=scale*cur[n]%p;
        if(k==K) break;
        for(int i=0;i<=M;i++) {
            rev[M-i]=cur[i]; rp[M-i]=prev[i];
            re[M-i]=e[i]=(int64_t)i*cur[i]%p;
        }
        for(int m=0;m<M;m++) {
            if(m<=k+1) {next[m]=fi[m]; continue;}
            int off=M-m-1;
            int64_t s=0,h=0,den=0;
            for(int i=0;i<(m+2)/2;i++) {
                s+=(int64_t)cur[i]*rev[off+i];
                h+=(int64_t)e[i]*re[off+i];
            }
            for(int i=0;i<m;i++) den+=(int64_t)next[i]*rp[M-m+i];
            int64_t val=((m+1LL)*(m+1)*(s%p)-4*(h%p)-den%p)%p;
            next[m]=(val<0 ? val+p : val);
        }
        int32_t *tmp=prev; prev=cur; cur=next; next=tmp;
    }
}
"""
# All dot products have <1024 terms, each <2^52; signed int64 is sufficient.
assert n+K < 1024
with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td, "cdf.so")
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    subprocess.run([cc, "-O3", "-march=native", "-std=c99", "-shared", "-fPIC",
                    "-x", "c", "-", "-o", path], input=src, text=True, check=True)
    lib = ctypes.CDLL(path)
    cdf = lib.cdf
    cdf.argtypes = [ctypes.c_int]*3 + [ctypes.POINTER(ctypes.c_int32)]
    cdf.restype = None
    small = (ctypes.c_int32*8)()
    cdf(8, 8, 65537, small)
    assert [b-a for a,b in zip([0]+list(small), small)] == [
        1,1429,14337,17557,6105,841,49,1]
    F = math.factorial(n)
    prod, p, count = 1, 1 << 26, 0
    u = [0]*K
    buf = (ctypes.c_int32*K)()
    while prod <= F:
        p = int(prevprime(p))
        cdf(n, K, p, buf)
        inv = pow(prod, -1, p)
        u = [a + prod*(((b-a)*inv) % p) for a,b in zip(u,buf)]
        prod *= p
        count += 1
    assert u[0] == 1 and u[1] == math.comb(2*n,n)//(n+1)
    assert all(a < b for a,b in zip(u,u[1:])) and u[-1] <= F
    print("CRT:", count, "primes;", prod.bit_length(), "modulus bits;",
          F.bit_length(), "factorial bits", flush=True)

P = [0] + [b-a for a,b in zip([0]+u,u)]
# Exact ratio summary (E,H): E=floor(log2 rho), H=floor(10^6 rho/2^E).
def key(num, den, shift=0):
    e = num.bit_length()-den.bit_length()
    if e >= 0:
        e -= num < (den << e)
    else:
        e -= (num << -e) < den
    h = (10**6*num)//(den << e) if e >= 0 else ((10**6*num) << -e)//den
    return e+shift, h

a = P
for r in range(9):
    hi = len(a)-1
    passed = True
    weakest = None
    for i in range(2,hi):
        A, B = a[i]**2, a[i-1]*a[i+1]
        passed &= A >= 3*B
        item = (key(A,B), i)
        if weakest is None or item < weakest:
            weakest = item
    print("exact integer depth", r, "k=2..", hi-1,
          "weakest (ratio key,k)", weakest, "all A>=3B:", passed, flush=True)
    if passed or r == 8:
        break
    a = [0] + [a[i]**2-a[i-1]*a[i+1] for i in range(1,hi)]
    for i,v in enumerate(a[1:],1):
        if v < 0:
            print("COUNTEREXAMPLE t,q,j =", t,i-center,r, "entry =",hex(v))
            raise SystemExit
        assert v > 0

# Independently iterate L on the full stencils to depth 40. Integer endpoints
# enclose each exact entry in [lo*2^e, hi*2^e]; no floating-point sign tests.
def down(z,s):
    return 0 if s >= z.bit_length() else z >> s
def up(z,s):
    return down(z-1,s)+1 if z else 0
def pack(lo,hi,e):
    s = max(0,hi.bit_length()-320)
    return down(lo,s),up(hi,s),e+s

a = [pack(v,v,0) for v in P]
for r in range(41):
    if r in (0,1,4,5,6,7,16,17,24,32,40):
        result = []
        for left,right in ((18,23),(24,90),(91,108)):
            lows, highs = [], []
            for i in range(left,right+1):
                l,h,e = a[i]
                ll,hl,el = a[i-1]
                lr,hr,er = a[i+1]
                sh = 2*e-el-er
                lows.append((key(l*l,hl*hr,sh),i))
                highs.append((key(h*h,ll*lr,sh),i))
            low, high = min(lows), min(highs)
            assert low == high
            assert all(i == high[1] or v > high[0] for v,i in lows)
            result.append((high[1], *high[0]))
        print("depth",r,"band minima (k,E,H), bands [18,23],[24,90],[91,108]:",
              result, flush=True)
    if r == 40:
        break
    b = [(0,0,0)]
    for i in range(1,len(a)-1):
        l,h,e = a[i]
        ll,hl,el = a[i-1]
        lr,hr,er = a[i+1]
        s = max(2*e,el+er)
        lo = down(l*l,s-2*e)-up(hl*hr,s-el-er)
        hi = up(h*h,s-2*e)-down(ll*lr,s-el-er)
        if lo <= 0:
            print("stencil requiring exact expansion:", (t,i-center,r),
                  "signed interval:",lo,hi,"times 2^",s)
            raise SystemExit
        b.append(pack(lo,hi,s))
    a = b
print("Certified strictly positive L^r entries for 1<=r<=40, 1<=k<=150-r:",
      sum(150-r for r in range(1,41)), flush=True)
```
