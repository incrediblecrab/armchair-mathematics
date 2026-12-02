```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
import time
import sympy as s

x = s.symbols("x")

def trace(p):
    k = (p+1)//2
    a = [0]*(k+1)
    a[0] = -1
    for j in (k, k-1):
        for i in range(j//2+1):
            a[j-2*i] += (-1)**i * (j*math.comb(j-i, i)//(j-i))
    T = s.Poly.from_list(a[::-1], x).exquo(s.Poly(x+1, x))
    if p % 24 in (5,19):
        T = T.exquo(s.Poly(x*x-3, x))
    return T

# An independently reproducible small certificate for the proposed pair.
T = trace(31)
mask = (1 << (T.degree()//2+1))-1
possible = mask
print("T31 =", T.as_expr())
for q in s.primerange(2, 100):
    _, fs = T.set_modulus(q).factor_list()
    ds = [f.degree() for f,e in fs for _ in range(e)]
    bits = 1
    for d in ds:
        bits |= bits << d
    if possible & bits != possible:
        possible &= bits
        print("q =", q, "degrees =", sorted(ds), "possible proper degrees <=",
              T.degree()//2, ":", [i for i in range(1,T.degree()) if possible>>i&1])
    if possible == 1:
        break
assert possible == 1

# Cross off rational factor degrees using several finite fields. For each
# squarefree reduction, extract all factors of degree at most the largest
# surviving candidate by distinct-degree factorization. Frobenius on the
# quotient is a precomputed matrix. A non-squarefree reduction is skipped.
src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using P=std::vector<uint8_t>;
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
template<int Q> int inv(int c){
    int u=1;while(u*c%Q!=1)++u;return u;
}
template<int Q> P divide(P a,const P& b,bool quotient){
    P v(a.size()>=b.size()?a.size()-b.size()+1:0);
    int h=inv<Q>(b.back());
    while(a.size()>=b.size()){
        int k=a.size()-b.size(), c=a.back()*h%Q;
        v[k]=c;
        for(int i=0;i<(int)b.size()-1;++i)
            a[i+k]=(a[i+k]+(Q-c)*b[i])%Q;
        a.pop_back(); trim(a);
    }
    if(quotient && !a.empty()) return {};
    return quotient?v:a;
}
template<int Q> P gcd(P a,P b){
    while(!b.empty()){P r=divide<Q>(a,b,false);a.swap(b);b.swap(r);}
    return a;
}
template<int Q> int degrees(int p,int bound,int* out){
    int k=(p+1)/2;
    P a(k+1),b(k+1),c(k+1);a[0]=2%Q;b[1]=1;
    for(int n=2;n<=k;++n){
        for(int i=0;i<=n;++i)c[i]=((i?b[i-1]:0)+Q-a[i])%Q;
        a.swap(b);b.swap(c);
    }
    for(int i=0;i<=k;++i)b[i]=(b[i]+a[i])%Q;
    b[0]=(b[0]+Q-1)%Q;
    P f=divide<Q>(b,P{1,1},true);
    if(p%24==5||p%24==19)f=divide<Q>(f,P{(Q-3%Q)%Q,0,1},true);
    if(f.empty()||f.back()!=1)return -2;
    int n=f.size()-1, count=0;
    P der(n);
    for(int i=1;i<=n;++i)der[i-1]=(i%Q)*f[i]%Q;
    trim(der);
    if(gcd<Q>(f,der).size()!=1)return -1;
    std::vector<uint8_t> M(n*n);
    P v(n),h(n),z(n);v[0]=1;h[1]=1;
    for(int j=0;j<n;++j){
        for(int i=0;i<n;++i)M[i*n+j]=v[i];
        if(j+1==n)break;
        for(int u=0;u<Q;++u){
            int m=Q-v.back();
            for(int i=n-1;i>=1;--i)v[i]=(v[i-1]+m*f[i])%Q;
            v[0]=m*f[0]%Q;
        }
    }
    for(int d=1;d<=bound && 2*d<=(int)f.size()-1;++d){
        for(int i=0;i<n;++i){
            unsigned w=0;
            const uint8_t* row=&M[n*i];
            for(int j=0;j<n;++j)w+=row[j]*h[j];
            z[i]=w%Q;
        }
        h.swap(z);
        P u=h;u[1]=(u[1]+Q-1)%Q;trim(u);
        P g=gcd<Q>(f,u);
        int e=g.size()-1;
        if(e%d)return -2;
        for(int j=0;j<e/d;++j)out[count++]=d;
        if(e){f=divide<Q>(f,g,true);if(f.empty())return -2;}
    }
    int rest=f.size()-1;
    if(rest>0 && rest<=bound)out[count++]=rest;
    return count;
}
extern "C" int run(int p,int q,int b,int* a){
#define CASE(Q) case Q:return degrees<Q>(p,b,a);
switch(q){CASE(2) CASE(3) CASE(5) CASE(7) CASE(11) CASE(13) CASE(17)
CASE(19) CASE(23) CASE(29) CASE(31) CASE(37) CASE(41) CASE(43) CASE(47)}
return -2;
}
"""
def bits_for(ds):
    b = 1
    for d in ds:
        b |= b << d
    return b

cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        lib = os.path.join(td, "degrees.so")
        subprocess.run([cc,"-std=c++14","-O3","-march=native","-shared","-fPIC",
                        "-x","c++","-","-o",lib],input=src,text=True,check=True)
        run = ctypes.CDLL(lib).run
        run.argtypes = [ctypes.c_int]*3+[ctypes.POINTER(ctypes.c_int)]
        out = (ctypes.c_int*2000)()
        def get(p,q,b):
            n = run(p,q,b,out)
            assert n != -2
            return None if n == -1 else list(out[:n])
        for p in (13,19,31,79,101):
            T = trace(p)
            for q in (2,3,5,7,11):
                _, fs = T.set_modulus(q).factor_list()
                for b in (3,T.degree()//2,T.degree()):
                    ds = get(p,q,b)
                    if any(e>1 for f,e in fs):
                        assert ds is None
                    else:
                        assert sorted(ds)==sorted(f.degree() for f,e in fs if f.degree()<=b)

        start=time.monotonic()
        unresolved, certified, used = [], [], {}
        for p in s.primerange(479,3001):
            if time.monotonic()-start>215:
                break
            degree=(p-1)//2-2*(p%24 in (5,19))
            possibles=(1<<(degree//2+1))-1
            for q in s.primerange(2,48):
                ds=get(p,q,possibles.bit_length()-1)
                if ds is not None:
                    possibles &= bits_for(ds)
                if possibles==1:
                    break
            if possibles==1:
                certified.append(p)
                used[q]=used.get(q,0)+1
            else:
                unresolved.append((p,[i for i in range(1,degree//2+1) if possibles>>i&1]))
                print("unresolved by degree sieve:",unresolved[-1],flush=True)
            if (len(certified)+len(unresolved))%25==0:
                print("through",p,"certified",len(certified),"elapsed",
                      round(time.monotonic()-start,1),flush=True)
        print("Final tested interval: 479 through",p if p in certified or any(
              a==p for a,b in unresolved) else s.prevprime(p),
              "certified",len(certified),"unresolved",unresolved,
              "last certifying modulus histogram",used,flush=True)
else:
    print("No native compiler; small modular certificate above still applies.")
```
