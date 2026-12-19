```python
from ctypes import CDLL, POINTER, c_int, c_uint32
from functools import cache
from math import factorial, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from sympy import prevprime
import sys
sys.set_int_max_str_digits(0)

# For width j let h=z-theta(log F_j), u=h', theta=z*d/dz.
# Radial Toda gives u=beta_j^2. The finite-boundary identity and
# the differentiated Szego identity give
# (z*u')^2-j^2*u^2=4*(1-u)*u*(h-z*u).
# Differentiate, cancel 2*u', and equate coefficients:
# (r^2-j^2)u_r=(2/r-4)u_(r-1)+[z^(r-1)]u*(6*u-4*h/z).
# u starts with z^j/(j!)^2. Finally F'_j=(1-h/z)*F_j.
src = r'''
#include <cstdint>
#include <vector>
using U=uint32_t;
using W=uint64_t;
static W dot(const U* a,const U* b,int len){
    W s=0;
    for(int i=0;i<len;i++) s+=W(a[i])*b[i];
    return s;
}
extern "C" void counts(int N,int k,U p,U* out){
    std::vector<U> inv(2*N+2),fac(N+1),ifac(N+1);
    inv[1]=fac[0]=ifac[0]=1;
    for(int i=2;i<=2*N+1;i++) inv[i]=p-W(p/i)*inv[p%i]%p;
    for(int i=1;i<=N;i++){
        fac[i]=W(fac[i-1])*i%p;
        ifac[i]=W(ifac[i-1])*inv[i]%p;
    }
    for(int e=0;e<4;e++){
        const int j=k-2+e;
        std::vector<U> u(N+1),vrev(N+1),qrev(N+1),f(N+1);
        for(int r=j;r<N;r++){
            if(r==j) u[r]=W(ifac[j])*ifac[j]%p;
            else{
                W t=4*W(p)+2*W(qrev[N-r+1])-4*W(u[r-1]);
                if(r>2*j)
                    t+=dot(&u[j],&vrev[N-r+1+j],r-2*j);
                U deninv=W(inv[r-j])*inv[r+j]%p;
                u[r]=(t%p)*deninv%p;
            }
            U q=W(u[r])*inv[r+1]%p;
            qrev[N-r]=q;
            vrev[N-r]=(4*W(p)+6*W(u[r])-4*W(q))%p;
        }
        f[0]=1;
        for(int s=1;s<=N;s++){
            U corr=0;
            if(s>j) corr=dot(f.data(),&qrev[N-s+1],s-j)%p;
            f[s]=W(p+f[s-1]-corr)*inv[s]%p;
            if(s>=N-2) out[4*(s-N+2)+e]=W(f[s])*fac[s]%p*fac[s]%p;
        }
    }
}
'''

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+t for i in range(1,min(n,cap)+1)
                 for t in parts(n-i,i))

def dim(shape):
    a=tuple(x+len(shape)-1-i for i,x in enumerate(shape))
    f,r=divmod(factorial(sum(shape))*prod(x-y for i,x in enumerate(a)
                                          for y in a[i+1:]),
               prod(map(factorial,a)))
    assert not r
    return f

def sciratio(a,b):
    if not a:
        return "0"
    assert a>0 and b>0
    e=len(str(a))-len(str(b))
    if a*10**max(-e,0)<b*10**max(e,0):
        e-=1
    d=5-e
    v=a*10**max(d,0)//(b*10**max(-d,0))
    assert 100000<=v<1000000
    return f"{v}*10^({e-5})"

primes=[]
def prime(i):
    while len(primes)<=i:
        primes.append(int(prevprime(primes[-1] if primes else 2**26)))
    return primes[i]

with TemporaryDirectory() as td:
    so=Path(td)/"counts.so"
    run(["c++","-x","c++","-std=c++11","-O3","-march=native","-shared",
         "-fPIC","-o",str(so),"-"],input=src,text=True,check=True)
    lib=CDLL(str(so))
    lib.counts.argtypes=[c_int,c_int,c_uint32,POINTER(c_uint32)]
    lib.counts.restype=None
    def modular(N,k,p):
        assert N<2048 and p<2**26 and 1<=k-2<=k+1<=N
        out=(c_uint32*12)()
        lib.counts(N,k,p,out)
        return list(out)

    # Independent RSK check on all 12 extracted entries at each test width.
    for k in range(3,14):
        got=modular(15,k,prime(0))
        want=[sum(dim(t)**2 for t in parts(n,j))%prime(0)
              for n in (13,14,15) for j in range(k-2,k+2)]
        assert got==want
    print("small-width and size checks passed",flush=True)

    def exact(N,k):
        bound=factorial(N)
        M=1
        a=[0]*12
        i=0
        while M<=bound:
            p=prime(i)
            vals=modular(N,k,p)
            t=pow(M,-1,p)
            a=[x+M*(((b-x)%p*t)%p) for x,b in zip(a,vals)]
            M*=p
            i+=1
        assert [x%prime(i) for x in a]==modular(N,k,prime(i))
        return [a[s:s+4] for s in (0,4,8)],i

    for family,ms in (("A",range(7,13)),("B",range(16,25))):
        for m in ms:
            if family=="A":
                k,n=14*m,14*m*m-1
            else:
                k,n=2*m+1,2*m*(m+1)
            rows,np=exact(n+1,k)
            for delta,C in zip((-1,0,1),rows):
                size=n+delta
                assert 0<C[0]<C[1]<C[2]<C[3]<=factorial(size)
                X,Y,Z=[v-u for u,v in zip(C,C[1:])]
                if family=="A":
                    def exc(j):
                        r=size-m*j
                        return (sum(dim((j,)*m+t)**2 for t in parts(r,j))
                                if r>=0 else 0)
                else:
                    def exc(j):
                        return dim((j,)*(size//j))**2 if size%j==0 else 0
                a,c,b=map(exc,(k-1,k,k+1))
                assert 0<=a<X and 0<=c<Y and 0<=b<Z
                R=(Y-c)**2-(X-a)*(Z-b)
                loss=a*Z+b*X-a*b
                gain=c*(2*Y-c)
                D=Y*Y-X*Z
                assert D==R-loss+gain
                if D<=0 or R<=0:
                    print("NONPOSITIVE",family,m,size,k,"C",C,"D",D,"R",R,flush=True)
                else:
                    print(family,m,delta,size,k,"primes",np,
                          "floor(1e18*D/Y^2)",10**18*D//(Y*Y),
                          "loss/R_down6",sciratio(loss,R),
                          "gain/R_down6",sciratio(gain,R),flush=True)
```
