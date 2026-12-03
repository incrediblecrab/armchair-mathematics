```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
from sympy import prevprime

t, K = 3, 150
n, center = t**6, 2*t**3
src = r"""
#include <stdint.h>
void cdf(int n,int K,int p,int32_t *out) {
    int M=n+K-1, cap=M+2;
    int32_t v[3][cap],inv[cap],fi[cap],rev[cap],e[cap],re[cap],rp[cap];
    int32_t *prev=v[0],*cur=v[1],*next=v[2];
    inv[1]=1; fi[0]=cur[0]=1;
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
            int64_t w=((m+1LL)*(m+1)*(s%p)-4*(h%p)-den%p)%p;
            next[m]=(w<0 ? w+p : w);
        }
        int32_t *tmp=prev; prev=cur; cur=next; next=tmp;
    }
}
"""
F = math.factorial(n)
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
    u, prod, p, count = [0]*K, 1, 1 << 26, 0
    buf = (ctypes.c_int32*K)()
    while prod <= F:
        p = int(prevprime(p))
        cdf(n,K,p,buf)
        inv = pow(prod,-1,p)
        u = [a + prod*(((b-a)*inv) % p) for a,b in zip(u,buf)]
        prod *= p
        count += 1
    p = int(prevprime(p))
    cdf(n,K,p,buf)
    assert all(a % p == b for a,b in zip(u,buf))
assert u[0] == 1 and u[1] == math.comb(2*n,n)//(n+1)
assert all(a < b for a,b in zip(u,u[1:])) and u[-1] <= F
P = [0]+[b-a for a,b in zip([0]+u,u)]
print("n, CRT primes, modulus bits, factorial bits:", n,count,prod.bit_length(),
      F.bit_length(), flush=True)

# [l,h]*2^e, with integer outward rounding. An exactly zero neighbor
# product has no exponent and must not influence the alignment exponent.
def down(z,s):
    return 0 if s >= z.bit_length() else z >> s

def up(z,s):
    return down(z-1,s)+1 if z else 0

def pack(l,h,e):
    s = max(0,h.bit_length()-384)
    return down(l,s),up(h,s),e+s

def step(a,r):
    b = [(0,0,0)]
    for i in range(1,len(a)-1):
        l,h,e = a[i]
        ll,hl,el = a[i-1]
        lr,hr,er = a[i+1]
        if hl*hr == 0:
            b.append(pack(l*l,h*h,2*e))
            continue
        s = max(2*e,el+er)
        lo = down(l*l,s-2*e)-up(hl*hr,s-el-er)
        hi = up(h*h,s-2*e)-down(ll*lr,s-el-er)
        if lo <= 0:
            print("needs exact expansion: t,q,j,lo,hi,e:",
                  t,i-center,r,lo,hi,s,flush=True)
            raise SystemExit
        b.append(pack(lo,hi,s))
    assert all(l > 0 for l,h,e in b[1:])
    return b

def ratio_key(num,den,shift):
    # For rho=(num/den)*2^shift, return E=floor(log2 rho),
    # H=floor(10^6*rho/2^E), without constructing enormous shifts.
    e = num.bit_length()-den.bit_length()
    if e >= 0:
        e -= num < (den << e)
    else:
        e -= (num << -e) < den
    h = (10**6*num)//(den << e) if e >= 0 else ((10**6*num) << -e)//den
    return e+shift,h

def rho(a,i):
    l,h,e = a[i]
    ll,hl,el = a[i-1]
    lr,hr,er = a[i+1]
    return (ratio_key(l*l,hl*hr,2*e-el-er),
            ratio_key(h*h,ll*lr,2*e-el-er))

def leading32(z):
    # Output (m,d) certifies m*2^d <= exact entry < (m+1)*2^d.
    l,h,e = z
    s = l.bit_length()-32
    assert s >= 0 and l >> s == h >> s
    return l >> s,e+s

a = [pack(v,v,0) for v in P]
bands = [(18,23),(24,90),(91,108)]
sites = (18,23,24,48,54,60,90,91,108)
first3 = {}
checked = 0
for r in range(K):
    if r:
        checked += len(a)-1
    for i in sites:
        if i not in first3 and i+1 < len(a):
            low,high = rho(a,i)
            assert (low >= (1,1500000)) == (high >= (1,1500000))
            if low >= (1,1500000):
                first3[i] = r
    if r in (0,4,7,16,17,24,40,64,80):
        minima = []
        for left,right in bands:
            if right+1 >= len(a):
                continue
            bounds = [(rho(a,i),i) for i in range(left,right+1)]
            high,i = min((v[1],i) for v,i in bounds)
            assert all(v[0] > high if j != i else v[0] == high
                       for v,j in bounds)
            minima.append((left,right,i,*high))
        print("r",r,"band minima (left,right,k,E,H)",minima,
              "center rho keys",rho(a,center),flush=True)
    if r in (17,40):
        print("r",r,"exact entry leading bounds (k,m,d)",
              [(i,*leading32(a[i])) for i in (18,54,108)],flush=True)
    if r+1 < K:
        a = step(a,r)
assert a == [(0,0,0),(1,1,0)] and checked == K*(K-1)//2
print("first depths with rho>=3 at fixed k:",sorted(first3.items()))
print("strictly positive entries:",checked,
      "on 1<=r<=149, 1<=k<=150-r; center through depth",K-center)
```
