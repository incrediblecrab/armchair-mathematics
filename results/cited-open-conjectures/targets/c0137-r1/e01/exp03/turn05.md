```python
import ctypes
import math
import shutil
import signal
import subprocess
import tempfile
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import sympy as s

x = s.symbols("x")
F = s.cyclotomic_poly(15, x, polys=True).set_domain(s.ZZ)
period_poly = s.Poly(1-x**15, x).exquo(F)
period = [int(period_poly.nth(i)) for i in range(15)]
fc = [int(F.nth(i)) for i in range(9)]

def even(q):
    return [sum(c*period[(j-i*q) % 15] for i,c in enumerate(fc) if i*q <= j)
            for j in range(0, 8*(q-1)+1, 2)]

def trace(e):
    d = (len(e)-1)//2
    old, cur = s.Poly(2,x), s.Poly(x,x)
    t = s.Poly(e[d],x)
    for j in range(1,d+1):
        t += e[d+j]*cur
        old, cur = cur, s.Poly(x,x)*cur-old
    return t

def mask(ds, D):
    m = 1
    for j in ds:
        m |= m << j
    return m & ((1 << (D+1))-1)

# A short, independently checkable irreducibility certificate for the seed.
t = trace(even(7))
print("q=7: T =", t.as_expr(), flush=True)
print("T(2) =", t.eval(2), "distinct roots in (-2,2) =", t.count_roots(-2,2),
      "of degree", t.degree(), flush=True)
poss = (1 << (t.degree()//2+1))-2
for p in s.primerange(2,200):
    fs = t.set_modulus(p).factor_list()[1]
    if any(e != 1 for _,e in fs):
        continue
    ds = [g.degree() for g,e in fs]
    nxt = poss & mask(ds,t.degree()//2)
    if nxt != poss:
        print("seed certificate: prime",p,"factor degrees",ds,flush=True)
    poss = nxt
    if not poss:
        break
assert not poss

# Exclude bounded-degree factors even at arbitrarily large q.
# A(Z)=Phi_12(Z)=(Z^6+1)/(Z^2+1), B(Z)=(Z-1)^2(Z+1).
# For |Z|=s>1, |A(Z)/B(Z)| >= s*f(s), where f increases on (1,infinity).
# At a root of E, A(Z)A(Z^q)=Z^((q+1)/2)B(Z)B(Z^q).
# Thus R^((q+1)/2)*f(R)*f(R^q)>1 bounds the house strictly below R.
# Dimitrov's house bound for a nonzero noncyclotomic algebraic integer
# of degree d is 2^(1/(4d)). The preceding run ruled out cyclotomics.
def f(z):
    return (1-z**-6)/((1+z**-2)*(1+z**-1)**3)

for q0,D,R in [(977,15,Q(89,88)), (1601,23,Q(134,133))]:
    assert R**q0 > 1000
    assert R**((q0+1)//2)*f(R)*f(Q(1000)) > 1
    assert R**(4*D) < 2
    print("All q >=",q0,": root radius <",R,
          "; excludes all noncyclotomic factors through degree",D,flush=True)

# Bridge 977 <= q < 1601 at degree 23. If an irreducible factor of E
# has root z of degree <=23, z+1/z has degree <=23 and is a root of T.
# Only the modular factors of T of degree <=23 need to be computed.
src = r'''
#include <algorithm>
#include <vector>
#include <cstdint>
using V=std::vector<int>;
static int p, inv[128];
static void trim(V& a){while(!a.empty() && a.back()==0)a.pop_back();}
static V rem(V a,const V& b,V* quo=nullptr){
    int m=int(b.size())-1,n=int(a.size())-1;
    if(quo)quo->assign(std::max(0,n-m+1),0);
    for(int k=n-m;k>=0;k--){
        int c=(a[k+m]%p)*inv[b[m]]%p;
        if(quo)(*quo)[k]=c;
        if(c)for(int j=0;j<m;j++)a[k+j]+=(p-c)*b[j];
    }
    if(n>=m)a.resize(m);
    for(int& v:a)v%=p;
    trim(a); return a;
}
static V gcd(V a,V b){
    while(!b.empty()){V h=rem(a,b);a.swap(b);b.swap(h);}return a;
}
static V mul(const V& a,const V& b,const V& f){
    if(a.empty()||b.empty())return {};
    V c(a.size()+b.size()-1);
    for(int i=0;i<(int)a.size();i++)if(a[i])
        for(int j=0;j<(int)b.size();j++)c[i+j]+=a[i]*b[j];
    return rem(c,f);
}
static V step(V a,const V& f){
    if(p<=3){
        if(a.empty())return {};
        V z((a.size()-1)*p+1);
        for(int i=0;i<(int)a.size();i++)z[p*i]=a[i];
        return rem(z,f);
    }
    int k=p;
    V b={1};
    while(k){
        if(k&1)b=mul(a,b,f);
        if(k>>=1)a=mul(a,a,f);
    }
    return b;
}
extern "C" int sieve(const int* e,int n,int prime,int D){
    p=prime; inv[1]=1;
    for(int i=2;i<p;i++)inv[i]=p-(p/i)*inv[p%i]%p;
    V f(n+1),a(n+1),b(n+1);
    a[0]=2%p;b[1]=1;f[0]=e[n];
    for(int j=1;j<=n;j++){
        for(int i=j%2;i<=j;i+=2)f[i]+=e[n+j]*b[i];
        if(j<n){
            for(int i=(j+1)%2;i<=j+1;i+=2){
                int v=(i?b[i-1]:0)-a[i];
                a[i]=v<0?v+p:v;
            }
            a.swap(b);
        }
    }
    for(int& v:f)v=(v%p+p)%p;
    V df(n),h={0,1};
    for(int i=1;i<=n;i++)df[i-1]=(i%p)*f[i]%p;
    trim(df);
    if(gcd(f,df).size()!=1)return -1;
    unsigned bits=1, limit=(1u<<(D+1))-1;
    for(int j=1;j<=D && 2*j<=(int)f.size()-1;j++){
        h=step(h,f);
        V w=h;
        if(w.size()<2)w.resize(2);
        w[1]=(w[1]+p-1)%p;trim(w);
        V g=gcd(f,w);
        int d=(int)g.size()-1;
        if(d){
            if(d%j)return -2;
            for(int i=0;i<d/j;i++)bits=(bits|(bits<<j))&limit;
            V quot;
            if(!rem(f,g,&quot).empty())return -2;
            f.swap(quot);h=rem(h,f);
        }
    }
    int d=(int)f.size()-1;
    if(d>0 && d<=D)bits=(bits|(bits<<d))&limit;
    return bits;
}
'''
class Budget(Exception):
    pass

def stop(*_):
    raise Budget

with tempfile.TemporaryDirectory() as tmp:
    cc = shutil.which("c++") or shutil.which("g++")
    path = str(Path(tmp)/"sieve.so")
    subprocess.run([cc,"-O3","-std=c++11","-shared","-fPIC","-x","c++","-","-o",path],
                   input=src, text=True, check=True)
    fn = ctypes.CDLL(path).sieve
    fn.argtypes = [np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags="C_CONTIGUOUS"),
                   ctypes.c_int,ctypes.c_int,ctypes.c_int]
    fn.restype = ctypes.c_int
    for q in (7,11,47):
        e = np.array(even(q),dtype=np.int32)
        T = trace(e.tolist())
        for p in (2,3,5,7,11):
            fs = T.set_modulus(p).factor_list()[1]
            expected = -1 if any(k>1 for g,k in fs) else mask([g.degree() for g,k in fs],23)
            assert fn(e,T.degree(),p,23)==expected

    done, unresolved = [], []
    signal.signal(signal.SIGALRM,stop)
    signal.alarm(265)
    try:
        for q in s.primerange(977,1601):
            e = np.array(even(q),dtype=np.int32)
            n = (len(e)-1)//2
            possible = (1<<24)-2
            for p in s.primerange(2,128):
                assert (p*n+n+3)*p*p < 2**31 if p<=3 else (2*n+3)*p*p < 2**31
                z = fn(e,n,p,possible.bit_length()-1)
                assert z != -2
                if z >= 0:
                    possible &= z
                if not possible:
                    break
            if possible:
                unresolved.append((q,[i for i in range(1,24) if possible>>i&1]))
            else:
                done.append(q)
            if (len(done)+len(unresolved))%15==0:
                print("Degree-23 sieve through q =",q,"unresolved:",unresolved,flush=True)
    except Budget:
        print("Time limit during q =",q,flush=True)
    finally:
        signal.alarm(0)
    print("Bridge primes certified:",len(done),"last:",done[-1] if done else None,
          "out of",len(list(s.primerange(977,1601))),"unresolved:",unresolved,flush=True)
```
