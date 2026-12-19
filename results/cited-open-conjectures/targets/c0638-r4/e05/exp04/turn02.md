```python
from array import array
from ctypes import CDLL, POINTER, c_uint32
from ctypes.util import find_library
from math import comb, factorial
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import prevprime

# Reconstruct all four inconclusive triples, starting with the switch at 48.
# F_k = sum C(s,k) z^s/(s!)^2. The radial Toda identity (2.47) gives
# z F_{k-1} F_{k+1} = F_k theta^2 F_k - (theta F_k)^2.
src = r'''
#include <stdint.h>
#include <vector>
#include <algorithm>
using U = uint32_t;
using I = int64_t;
extern "C" void cumul(int n,int lo,int hi,U p,U *out) {
    int M=n+hi;
    std::vector<U> a(M+1),b(M+1),c(M+1),d(M+1),e(M+1),inv(M+1);
    a[0]=b[0]=inv[1]=1;
    U f=1, nf=1;
    for(int s=1;s<=M;s++){
        if(s>1) inv[s]=p-(uint64_t)(p/s)*inv[p%s]%p;
        f=(uint64_t)f*inv[s]%p; b[s]=(uint64_t)f*f%p;
        if(s<=n) nf=(uint64_t)nf*s%p;
    }
    nf=(uint64_t)nf*nf%p;
    for(int k=1;k<=hi;k++){
        if(k>=lo) out[k-lo]=(uint64_t)b[n]*nf%p;
        if(k==hi) break;
        int end=M-k;
        for(int t=0;t<=end;t++) {
            d[t]=(uint64_t)t*b[t]%p;
            e[t]=(uint64_t)t*d[t]%p;
        }
        for(int q=0;q<end;q++){
            int s=q+1;
            I u=0,v=0,w=0;
            for(int t=0;t<=s;t++){
                u+=(I)b[s-t]*e[t]; v+=(I)d[s-t]*d[t];
            }
            for(int t=1;t<=q;t++) w+=(I)a[t]*c[q-t];
            I y=(u-v-w)%p; c[q]=y<0?y+p:y;
        }
        a.swap(b); b.swap(c);
    }
}
'''

n,lo,hi=730,43,49
start=monotonic()
with TemporaryDirectory() as td:
    cpp, lib = Path(td)/"t.cpp", Path(td)/"t.so"
    cpp.write_text(src)
    run([which("c++") or "g++","-O3","-march=native","-shared","-fPIC",str(cpp),"-o",str(lib)],check=True)
    from ctypes import c_int
    fn=CDLL(str(lib)).cumul
    fn.argtypes=[c_int,c_int,c_int,c_uint32,POINTER(c_uint32)]
    fn.restype=None
    def reconstruct(n,lo,hi):
        M,p=1,1<<25
        assert (n+hi+2)*2*p*p < 1<<63
        x=[0]*(hi-lo+1)
        residue=(c_uint32*len(x))()
        bound=factorial(n)
        ct=0
        while M<=bound:
            p=int(prevprime(p))
            fn(n,lo,hi,p,residue)
            inv=pow(M,-1,p)
            x=[u+M*((int(v)-u)*inv%p) for u,v in zip(x,residue)]
            M*=p
            ct+=1
        assert all(0<=v<=bound for v in x)
        return x,ct,M.bit_length()
    test,_,_=reconstruct(6,1,6)
    assert test==[1,132,513,704,719,720],test
    C,ct,bits=reconstruct(n,lo,hi)

P={k:C[k-lo]-C[k-lo-1] for k in range(lo+1,hi+1)}
def one_site(n,j):
    # Lemma 3.7, coefficient [v^(n-j)] in U.
    ans=0
    term=1
    for h in range(n-j+1):
        v=term*comb(2*(n-h)-1,n-j-h)
        ans+=-v if (n-j-h)%2 else v
        term=term*(n-h)**2//(h+1)
    return ans
print("n, CRT primes, product bits, n! bits:", n,ct,bits,factorial(n).bit_length())
print("j, floor(10^24 D/P_j^2), floor(10^24 D/A_j^2), mass triple mod 1000000007")
for j in (48,47,46,45):
    u,v,w=P[j-1],P[j],P[j+1]
    D=v*v-u*w
    A=one_site(n,j)
    assert 0<v<=A
    print(j,10**24*D//(v*v),10**24*D//(A*A),tuple(z%1000000007 for z in (u,v,w)))
print("elapsed seconds",round(monotonic()-start,2),"native arithmetic libraries",
      {p:find_library(p) for p in ("gmp","gmpxx","flint")})
```
