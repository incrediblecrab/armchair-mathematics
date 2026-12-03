```python
from array import array
from ctypes import CDLL, POINTER, c_uint64
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from sympy import prevprime

# Write D_k(t) for Gessel's determinant and S_k=e^{-t}D_k.
# The contiguous-minor Toda identity is
# S_{k-1}S_{k+1}=S_k^2 + (t S_k')' S_k - t(S_k')^2.
# S_k=1+O(t^{k+1}), since F_k(d)=d! for d<=k.
# At degree n it determines [t^{n+1}]S_k with multiplier (n+1)^2.
N = 521
src = r'''
#include <cstdint>
using u=uint64_t;
using wide=__uint128_t;
using swide=__int128_t;
constexpr int N=521;
static u s[N+2][N+1];
static u mul(u a,u b,u p){return (wide)a*b%p;}
extern "C" void rows(u p,u* out){
    u inv[N+1]={},fi[N+1]={},fac2[N+1]={},inv2[N+1]={};
    inv[1]=fi[0]=fac2[0]=1;
    for(int i=1;i<=N;i++){
        if(i>1)inv[i]=p-mul(p/i,inv[p%i],p);
        inv2[i]=mul(inv[i],inv[i],p);
        fi[i]=mul(fi[i-1],inv[i],p);
        fac2[i]=mul(fac2[i-1],(u)i*i,p);
        s[0][i]=(i%2?p-fi[i]:fi[i]);
    }
    for(int k=0;k<=N+1;k++)s[k][0]=1;
    for(int n=1;n<N;n++)for(int k=1;k<=n;k++){
        auto lo=s[k-1], mid=s[k], hi=s[k+1];
        swide v=(swide)lo[n]+hi[n]-2*mid[n];
        for(int a=k;a+k+2<=n;a++)v+=(swide)lo[a]*hi[n-a];
        for(int a=k+1;a+k+1<=n;a++)v-=(swide)mid[a]*mid[n-a];
        for(int a=k+1;2*a<=n;a++){
            int b=n+1-a;
            v-=(swide)mid[a]*mid[b]*((b-a)*(b-a));
        }
        swide rem=v%(swide)p;
        mid[n+1]=mul(u(rem<0?rem+p:rem),inv2[n+1],p);
    }
    for(int n=1;n<=N;n++)for(int k=1;k<=n;k++){
        wide v=fi[n];
        for(int a=k+1;a<=n;a++)v+=(wide)s[k][a]*fi[n-a];
        out[n*(n+1)/2+k]=mul(v%p,fac2[n],p);
    }
}
'''
fac = [factorial(d) for d in range(N+1)]
off = [d*(d+1)//2 for d in range(N+2)]
vals = [0]*off[-1]
vals[0] = 1
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"rows.cpp").write_text(src)
    run(["c++","-O3","-std=c++17","-shared","-fPIC",str(path/"rows.cpp"),
         "-o",str(path/"rows.so")], check=True)
    lib = CDLL(str(path/"rows.so"))
    lib.rows.argtypes = [c_uint64, POINTER(c_uint64)]
    lib.rows.restype = None
    buf = array("Q", [0])*len(vals)
    ptr = (c_uint64*len(buf)).from_buffer(buf)
    M, p, num, first = 1, 1 << 47, 0, 1
    while M <= fac[N]:
        p = int(prevprime(p))
        lib.rows(p, ptr)
        invM = pow(M,-1,p)
        while first <= N and fac[first] < M:
            first += 1
        for j in range(off[first], len(vals)):
            x = vals[j]
            vals[j] = x + M*((buf[j]-x)*invM % p)
        M *= p
        num += 1
        if num%25 == 0:
            print("CRT primes completed:",num,flush=True)
print("Reconstruction:",num,"primes,",M.bit_length(),"bits; bound 521! has",
      fac[N].bit_length(),"bits.")
def F(d,k):
    return 0 if k<0 else vals[off[d]+min(d,k)]
def h(d,k):
    return F(d,k)-F(d,k-1)

for d in range(1,N+1):
    assert F(d,1)==1 and F(d,2)==comb(2*d,d)//(d+1)
    assert all(h(d,k)>0 for k in range(1,d+1))
    assert sum(h(d,k) for k in range(1,d+1))==fac[d]
assert [h(8,k) for k in range(1,9)]==[1,1429,14337,17557,6105,841,49,1]

counts = [[0,0,0] for _ in range(3)]  # strict in proposed direction, tie, reversal
first_bad = [None]*3
for d in range(1,521):
    prev = [None]*3
    example = []
    for k in range(1,d+1):
        H = h(d,k)
        Eout = (d+1)*F(d,k)-F(d+1,k)
        Ein = d*F(d-1,k-1)-F(d,k-1)
        C = H-Ein
        W = Ein-h(d-1,k-1)
        assert 0<=Eout<=(d+1)*H and 0<=Ein<=H and 0<=W<=C
        assert (C==0)==(k==d)
        means = [(Eout,(d+1)*H), (Ein,H), (W,C) if C else None]
        if d==5:
            example.append(tuple(str(Fraction(*v)) if v else None for v in means))
        for z,cur in enumerate(means):
            if cur and prev[z]:
                a,b = prev[z]
                c,e = cur
                margin = (a*e-b*c) if z==0 else (b*c-a*e)
                counts[z][0 if margin>0 else 1 if margin==0 else 2] += 1
                if margin<0 and first_bad[z] is None:
                    first_bad[z]=(d,k-1,k,str(Fraction(a,b)),str(Fraction(c,e)))
            prev[z]=cur
    if d==5:
        print("Size 5, widths in order: (U,D,tilted D):",example)
print("Sizes 1..520: (strict,tie,reversal)")
for name,ct,bad in zip(("U decreasing","D increasing","tilted D increasing"),counts,first_bad):
    print(name,ct,"first reversal:",bad)
```
