```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
import time
from sympy import prevprime

# Complete the t=3 row: a whole-row stopping certificate also decides every
# soft-edge depth beyond the boundary of the previously computed triangle.
t = 3
n, center = t**6, 2*t**3
src = r"""
#include <stdint.h>
static inline int32_t mod(int64_t x,int p) {
    int32_t y=x%p; return y<0 ? y+p : y;
}
void cdf(int n,int K,int p,int32_t *out) {
    int M=n+K-1, cap=M+2;
    int32_t v[3][cap],inv[cap],fi[cap],rev[cap],e[cap],re[cap],rp[cap];
    int32_t *prev=v[0],*cur=v[1],*next=v[2];
    inv[1]=1; fi[0]=1; cur[0]=1; cur[1]=0; prev[0]=0;
    int64_t fact=1;
    for(int i=1;i<=M;i++) {
        if(i>1) inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;
        fi[i]=(int64_t)fi[i-1]*inv[i]%p;
        prev[i]=(i&1) ? p-fi[i] : fi[i];
        if(i>=2) {
            int32_t z=mod(-2LL*(i-1)*cur[i-1]-cur[i-2],p);
            cur[i]=((int64_t)z*inv[i]%p)*inv[i]%p;
        }
        if(i<=n) fact=fact*i%p;
    }
    cur[0]=0;
    int64_t scale=fact*fact%p;
    /* prev,cur,next hold H_i-1, H_i=exp(-x)D_i=1+O(x^(i+1)).
       H_(k+1) H_(k-1) = H_k^2 + H_k(H_k'+xH_k'')-x(H_k')^2. */
    for(int k=1;k<=K;k++,M--) {
        int64_t val=fi[n];
        for(int i=k+1;i<=n;i++) val+=(int64_t)cur[i]*fi[n-i];
        out[k-1]=scale*(val%p)%p;
        if(k==K) break;
        for(int i=0;i<=M;i++) {
            rev[M-i]=cur[i]; rp[M-i]=prev[i];
            re[M-i]=e[i]=(int64_t)i*cur[i]%p;
        }
        for(int m=0;m<=k+1 && m<M;m++) next[m]=0;
        for(int m=k+2;m<M;m++) {
            int64_t sq=0,s=0,h=0,den=0;
            for(int i=k+1;i<=m-k-1;i++)
                sq+=(int64_t)cur[i]*rev[M-m+i];
            for(int i=k+1;i<(m+2)/2;i++) {
                s+=(int64_t)cur[i]*rev[M-m-1+i];
                h+=(int64_t)e[i]*re[M-m-1+i];
            }
            for(int i=k+2;i<=m-k;i++)
                den+=(int64_t)next[i]*rp[M-m+i];
            int64_t w=2LL*cur[m]-prev[m]+(sq%p)-(den%p)
                     +(m+1LL)*(m+1)*(cur[m+1]+s%p)-4*(h%p);
            next[m]=mod(w,p);
        }
        int32_t *tmp=prev; prev=cur; cur=next; next=tmp;
    }
}
"""
# Every dot product has <2048 nonnegative terms strictly below 2^52.
assert 2*n < 2048
tic = time.monotonic()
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
    cdf(8,8,65537,small)
    assert [b-a for a,b in zip([0]+list(small),small)] == [
        1,1429,14337,17557,6105,841,49,1]
    u, prod, p, count = [0]*n, 1, 1<<26, 0
    F = math.factorial(n)
    buf = (ctypes.c_int32*n)()
    while prod <= F:
        p = int(prevprime(p))
        cdf(n,n,p,buf)
        inv = pow(prod,-1,p)
        u = [a + prod*(((b-a)*inv)%p) for a,b in zip(u,buf)]
        prod *= p
        count += 1
        if count in (1,64,128,192):
            print("CRT primes done:",count,"seconds:",round(time.monotonic()-tic,1),
                  flush=True)
    p = int(prevprime(p))
    cdf(n,n,p,buf)
    assert all(a%p==b for a,b in zip(u,buf))
P = [0]+[b-a for a,b in zip([0]+u,u)]+[0]
assert min(P[1:-1])>0 and P[1]==P[n]==1 and P[n-1]==(n-1)**2
assert sum(P)==F and u[1]==math.comb(2*n,n)//(n+1)
print("complete row, n, CRT count, modulus bits, factorial bits:",
      n,count,prod.bit_length(),F.bit_length(),flush=True)

# [l,h]*2^e with exact outward integer rounding. On a negative interval
# or an inconclusive one, expand the actual integer stencil before reporting.
def pack(l,h,e):
    if h==0:
        return (0,0,0)
    s=max(0,h.bit_length()-384)
    return (l>>s,((h-1)>>s)+1,e+s)
def ceilshift(h,s):
    return ((h-1)>>s)+1 if h else 0
def exact_entry(i,r):
    a=[P[k] if 1<=k<=n else 0 for k in range(i-r,i+r+1)]
    for _ in range(r):
        a=[v*v-u*w for u,v,w in zip(a,a[1:],a[2:])]
    return a[0]
def step(a,r):
    b=[(0,0,0)]
    for i in range(1,n+1):
        l,h,e=a[i]; ll,hl,el=a[i-1]; lr,hr,er=a[i+1]
        if hl*hr==0:
            b.append(pack(l*l,h*h,2*e))
            continue
        s=max(2*e,el+er)
        lo=((l*l)>>(s-2*e))-ceilshift(hl*hr,s-el-er)
        hi=ceilshift(h*h,s-2*e)-((ll*lr)>>(s-el-er))
        if lo<=0:
            z=exact_entry(i,r+1)
            if z<0:
                print("COUNTEREXAMPLE t,q,j,entry (hex):",t,i-center,r,hex(z))
                raise SystemExit
            lo,hi,s=z,z,0
        b.append(pack(lo,hi,s))
    return b+[(0,0,0)]

S=10**12
def floor_ratio(num,den,shift):
    if shift>=0:
        return ((num*S)<<shift)//den
    return (num*S)//(den<<-shift)
def ratio(a,i):
    l,h,e=a[i]; ll,hl,el=a[i-1]; lr,hr,er=a[i+1]
    return (floor_ratio(l*l,hl*hr,2*e-el-er),
            floor_ratio(h*h,ll*lr,2*e-el-er))
def minimum(a,I):
    # First compare binary exponents, so enormous left-tail ratios never
    # require constructing large shifted integers merely to discard them.
    vals=[]
    for i in I:
        l,h,e=a[i]; ll,hl,el=a[i-1]; lr,hr,er=a[i+1]
        num,den=l*l,hl*hr
        d=num.bit_length()-den.bit_length()
        if d>=0:
            d-=num<(den<<d)
        else:
            d-=(num<<-d)<den
        vals.append((d+2*e-el-er,i))
    dmin=min(vals)[0]
    cand=[(ratio(a,i),i) for d,i in vals if d<=dmin+1]
    hi,i=min((v[1],i) for v,i in cand)
    assert hi < (S<<(dmin+2)) and all(
        v[0]>hi if j!=i else v[0]==hi for v,j in cand)
    return i,hi

a=[pack(v,v,0) for v in P]
for r in range(10):
    assert all(l>0 for l,h,e in a[1:-1])
    i,m=minimum(a,range(2,n))
    ksoft,msoft=minimum(a,range(18,109))
    # m/S <= min rho < (m+1)/S; compare endpoints with R exactly.
    passR=(2*m>=3*S and (2*m-3*S)**2>=5*S*S)
    if not passR:
        assert 2*(m+1)<3*S or (2*(m+1)-3*S)**2<5*S*S
    print("depth, global (k,floor(1e12*rho)), soft (k,floor(1e12*rho)), passes R:",
          r,(i,m),(ksoft,msoft),passR,flush=True)
    if passR:
        # Independently expand the unrestricted integer stencil of the
        # weakest triple at the first successful depth.
        x,y,z=[exact_entry(j,r) for j in (i-1,i,i+1)]
        A,B=y*y,x*z
        assert A*S//B==m and 2*A-3*B>0 and (2*A-3*B)**2>=5*B*B
        print("whole-row all-depth certificate; exact weakest triple checked;",
              "A,B bit lengths:",A.bit_length(),B.bit_length(),flush=True)
        break
    a=step(a,r)
else:
    print("no whole-row stopping certificate through depth 9")
```
