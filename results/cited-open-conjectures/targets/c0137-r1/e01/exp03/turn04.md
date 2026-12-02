```python
import ctypes
import math
import shutil
import signal
import subprocess
import tempfile
from pathlib import Path
from time import monotonic

import numpy as np
import sympy as s

# For reciprocal E of degree 2d, write E(Y)=Y^d T(Y+1/Y).
# Certify T irreducible by intersecting the possible rational factor
# degrees from squarefree modular factorizations. A sign change of T in
# (-2,2) then certifies E irreducible: z^2-t*z+1 has negative
# discriminant at a real embedding of Q[t]/T.

kernel = r'''
#include <algorithm>
#include <vector>
using P=std::vector<int>;
static int p, invs[128];
static void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
static P rem(P a,const P& b,P* quotient=nullptr){
    int n=(int)a.size()-1, m=(int)b.size()-1;
    if(quotient)quotient->assign(std::max(0,n-m+1),0);
    for(int k=n-m;k>=0;k--){
        int c=(a[k+m]%p)*invs[b[m]]%p;
        if(quotient)(*quotient)[k]=c;
        if(c)for(int j=0;j<m;j++)a[k+j]+=(p-c)*b[j];
    }
    if(n>=m)a.resize(m);
    for(int& v:a)v%=p;
    trim(a);
    return a;
}
static P gcd(P a,P b){
    while(!b.empty()){P t=rem(a,b);a.swap(b);b.swap(t);}
    return a;
}
static P mul(const P& a,const P& b,const P& f){
    if(a.empty()||b.empty())return {};
    P c(a.size()+b.size()-1);
    for(int i=0;i<(int)a.size();i++)if(a[i])
        for(int j=0;j<(int)b.size();j++)c[i+j]+=a[i]*b[j];
    return rem(c,f);
}
static P frob(P a,const P& f){
    int e=p;
    P b={1};
    while(e){
        if(e&1)b=mul(b,a,f);
        if(e>>=1)a=mul(a,a,f);
    }
    return b;
}
extern "C" int degrees(const int* coeff,int n,int prime,int* out){
    p=prime;
    invs[1]=1;
    for(int i=2;i<p;i++)invs[i]=p-(p/i)*invs[p%i]%p;
    P f(coeff,coeff+n+1), der(n), h={0,1};
    for(int j=1;j<=n;j++)der[j-1]=(j%p)*f[j]%p;
    trim(der);
    if(gcd(f,der).size()!=1)return -1;
    int count=0;
    for(int k=1;2*k<=(int)f.size()-1;k++){
        h=frob(h,f);
        P t=h;
        if(t.size()<2)t.resize(2);
        t[1]=(t[1]+p-1)%p;
        trim(t);
        P g=gcd(f,t);
        int d=(int)g.size()-1;
        if(d){
            if(d%k)return -2;
            for(int j=0;j<d/k;j++)out[count++]=k;
            P quotient;
            if(!rem(f,g,&quotient).empty())return -2;
            f.swap(quotient);
            h=rem(h,f);
        }
    }
    if(f.size()>1)out[count++]=(int)f.size()-1;
    return count;
}
'''

x = s.symbols("x")
F = s.cyclotomic_poly(15, x, polys=True).set_domain(s.ZZ)
den = s.Poly(1-x**15, x).exquo(F)
period = [int(den.nth(i)) for i in range(15)]
fc = [int(F.nth(i)) for i in range(9)]

def even_coeff(q):
    # Phi_15q(x)=Phi_15(x^q)/Phi_15(x); ascending coefficients of E.
    return [sum(c*period[(j-i*q)%15] for i,c in enumerate(fc) if i*q<=j)
            for j in range(0,8*(q-1)+1,2)]

def trace_poly(e):
    d = (len(e)-1)//2
    assert e == e[::-1] and e[-1] == 1
    t = [e[d]]+[0]*d
    prev, cur = [2], [0,1]
    for j in range(1,d+1):
        if e[d+j]:
            for i in range(j%2,j+1,2):
                t[i] += e[d+j]*cur[i]
        if j != d:
            nxt = [0]+cur
            for i in range((j-1)%2,j,2):
                nxt[i] -= prev[i]
            prev, cur = cur, nxt
    assert t[-1] == 1 and sum(v*2**i for i,v in enumerate(t)) == 1
    return t

def negative_point(t):
    for b in (1,2,3,4,5,7,11,17,31,61):
        for a in range(-2*b+1,2*b):
            if math.gcd(a,b)!=1:
                continue
            v, scale = t[-1], 1
            for c in reversed(t[:-1]):
                scale *= b
                v = v*a+c*scale
            if v < 0:
                return a,b

class Budget(Exception):
    pass

def stop(*_):
    raise Budget

start = monotonic()
done, pending = [], []
q = None
with tempfile.TemporaryDirectory() as tmp:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    dll = None
    if cc:
        path = str(Path(tmp)/"sieve.so")
        subprocess.run([cc,"-O3","-std=c++11","-shared","-fPIC","-x","c++","-","-o",path],
                       input=kernel,text=True,check=True)
        dll = ctypes.CDLL(path)
        arr = np.ctypeslib.ndpointer(dtype=np.int32, ndim=1, flags="C_CONTIGUOUS")
        dll.degrees.argtypes = [arr,ctypes.c_int,ctypes.c_int,arr]
        dll.degrees.restype = ctypes.c_int

    def degrees(t,p):
        n = len(t)-1
        if dll is None:
            f = s.Poly.from_list(t[::-1],x,modulus=p)
            if f.gcd(f.diff()).degree():
                return None
            return [g.degree() for g,m in f.factor_list()[1]]
        # All C accumulators are nonnegative and below 2^31.
        assert p<128 and (2*n+3)*p*p < 2**31
        v = np.array([a%p for a in t],dtype=np.int32)
        out = np.empty(n,dtype=np.int32)
        count = dll.degrees(v,n,p,out)
        if count == -1:
            return None
        assert count>0
        ds = out[:count].tolist()
        assert sum(ds)==n and min(ds)>0
        return ds

    for q0 in (7,11):
        e = even_coeff(q0)
        E = s.Poly.from_list(e[::-1],x,domain=s.ZZ)
        f = s.cyclotomic_poly(15*q0,x,polys=True)
        assert e == [int(f.nth(2*i)) for i in range(len(e))]
        t = trace_poly(e)
        for p in (2,3,5,7,11,13,17,19):
            fac = s.Poly.from_list(t[::-1],x,modulus=p).factor_list()[1]
            ds = degrees(t,p)
            if any(m!=1 for g,m in fac):
                assert ds is None
            else:
                assert sorted(ds)==sorted(g.degree() for g,m in fac)
    print("Modular sieve cross-checked; native kernel:",bool(dll),flush=True)

    signal.signal(signal.SIGALRM,stop)
    signal.alarm(270)
    try:
        for q in s.primerange(113,2000):
            t = trace_poly(even_coeff(q))
            d = len(t)-1
            point = negative_point(t)
            possible = (1 << (d//2+1))-2  # degrees 1 through floor(d/2)
            cert = []
            for p in s.primerange(2,128):
                ds = degrees(t,p)
                if ds is None:
                    continue
                mask = 1
                for j in ds:
                    mask |= mask << j
                if possible & mask != possible:
                    cert.append((p,ds))
                possible &= mask
                if not possible:
                    break
            if possible or point is None:
                pending.append(q)
                print("UNRESOLVED q =",q,"remaining factor degrees =",
                      [j for j in range(1,d//2+1) if possible>>j&1],
                      "negative point =",point,flush=True)
            else:
                done.append(q)
                if len(done)==1:
                    print("q =",q,"trace degree =",d,"T(a/b)<0 at",point,
                          "certificate (prime, factor degrees) =",cert,flush=True)
                if len(done)%10==0:
                    print("Certified",len(done),"new bases; latest q =",q,
                          "seconds =",round(monotonic()-start,1),flush=True)
    except Budget:
        print("Time limit during q =",q)
    finally:
        signal.alarm(0)
        print("Base irreducibility certified:",done)
        print("Unresolved among finished bases:",pending)
```
