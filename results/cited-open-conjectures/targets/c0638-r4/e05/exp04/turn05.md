```python
from ctypes import CDLL, POINTER, c_int, c_uint32
from math import comb, factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import prevprime

# For Q=exp(-z) F_k put sigma=-theta log Q and h=sigma'=beta_k(sqrt(z))^2.
# The differentiated hard-edge sigma equation is
# (theta^2-k^2)h=2 sigma-4zh-4 sigma h+6zh^2,  sigma(0)=0.
# Hence two ordinary convolutions suffice; no march through lower k.
src=r'''
#include <cstdint>
#include <vector>
using U=uint32_t;
using W=uint64_t;
using V=std::vector<U>;
static inline W dot(const U* a,const U* b,int count){
    W s=0; for(int j=0;j<count;++j) s+=W(a[j])*b[-j]; return s;
}
extern "C" U calc(int n,int k,U p){
    V inv(n+k+2), h(n+1), b(n+1), c(n+1), F(n+1);
    inv[1]=1; F[0]=1;
    for(int s=2;s<=n+k+1;s++) inv[s]=p-W(p/s)*inv[p%s]%p;
    for(int r=1;r<=n;r++){
        if(r==k) h[r]=W(F[r-1])*inv[r]%p,h[r]=W(h[r])*h[r]%p;
        if(r>k){
            int count=r-2*k;
            W v=count>0?dot(&c[k],&h[r-1-k],count)%p:0;
            v=(v+2ULL*b[r-1]+4ULL*(p-h[r-1]))%p;
            h[r]=v*inv[r-k]%p*inv[r+k]%p;
        }
        b[r]=W(h[r])*inv[r+1]%p;
        c[r]=(6ULL*h[r]+4ULL*(p-b[r]))%p;
        W sum=r>k?dot(&b[k],&F[r-1-k],r-k)%p:0;
        F[r]=W(F[r-1]+p-sum)*inv[r]%p;
    }
    U nf=1;
    for(int i=1;i<=n;i++) nf=W(nf)*i%p;
    return W(F[n])*nf%p*nf%p;
}
'''
def one_site(n,j):
    # Lemma 3.7, with each signed summand updated by a rational ratio.
    r=n-j
    v=comb(2*n-1,r)*(-1 if r%2 else 1)
    total=v
    for h in range(r):
        a,b=2*(n-h)-1,r-h
        v,rem=divmod(-v*(n-h)**2*b*(a-b),(h+1)*a*(a-1))
        assert not rem
        total+=v
    return total

with TemporaryDirectory() as td:
    path,lib=Path(td)/"cdf.cpp",Path(td)/"cdf.so"
    path.write_text(src)
    run(["c++","-O3","-march=native","-shared","-fPIC",str(path),"-o",str(lib)],check=True)
    calc=CDLL(str(lib)).calc
    calc.argtypes=[c_int,c_int,c_uint32]
    calc.restype=c_uint32
    def reconstruct(n,order):
        start=monotonic()
        M,p=1,1<<25
        assert n*p*p<1<<64
        mods=[]
        bound=factorial(n)
        while M<=bound:
            p=int(prevprime(p))
            mods.append((p,M,pow(M,-1,p)))
            M*=p
        check=int(prevprime(p))
        print("n, CRT moduli, modulus bits, factorial bits:",n,len(mods),M.bit_length(),bound.bit_length(),flush=True)
        C={}
        printed=set()
        for k in order:
            x=0
            for p,m,t in mods:
                x+=m*((calc(n,k,p)-x)*t%p)
            assert 0<=x<=bound and x%check==calc(n,k,check)
            C[k]=x
            for j in sorted(C,reverse=True):
                if j in printed or not {j-2,j-1,j,j+1}<=C.keys():
                    continue
                u,v,w=(C[h]-C[h-1] for h in (j-1,j,j+1))
                D=v*v-u*w
                A=one_site(n,j)
                assert 0<v<=A
                vals=(10**24*D//(v*v),10**24*D//(A*A))
                if (n,j)==(730,48):
                    assert vals==(170020864783166999065887,136740698759158774110620)
                print("j, floor(10^24 D/P^2), floor(10^24 D/A^2), mass triple mod 1000000007:",
                      j,*vals,tuple(y%1000000007 for y in (u,v,w)),flush=True)
                printed.add(j)
            print("finished k",k,"elapsed",round(monotonic()-start,2),flush=True)
        return C
    assert [calc(6,k,1000003) for k in range(1,7)]==[1,132,513,694,719,720]
    reconstruct(730,[46,47,48,49])
    reconstruct(4097,[119,120,121,122,118,117,116,115,114])
```

