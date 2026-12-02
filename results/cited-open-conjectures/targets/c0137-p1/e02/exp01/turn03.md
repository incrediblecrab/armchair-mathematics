```python
import ctypes
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import sympy as sp

# For q>5 the coefficient of x^3 in S is 1 (expand 1/Phi_3+1/Phi_10
# through degree 3). Thus S is primitive. Also S(1)=2. If its trace is
# irreducible but the lift splits, the lift is a pair of reciprocal
# irreducibles, hence S(1) is a signed integer square. This rules out
# splitting on lifting for every parameter, without a real-root search.

def lucas(n):
    a = [0]*(n+1)
    c = 1
    for j in range(n//2+1):
        a[n-2*j] = c
        if j < n//2:
            c = -c*(n-2*j)*(n-2*j-1)//((j+1)*(n-j-1))
    return a

def quotient(a, b):
    a = a.copy()
    d = len(b)-1
    out = [0]*(len(a)-d)
    for i in reversed(range(len(out))):
        out[i] = a[i+d]
        for j in range(d+1):
            a[i+j] -= out[i]*b[j]
    assert not any(a)
    return out

def trace(q):
    a, b, c = lucas(2*q-1), lucas(2*q), lucas(q)
    a[0] += 1
    b[0] += 1
    for j, v in enumerate(c):
        b[j] -= v
    h = [v+w for v, w in zip(quotient(a,[1,1]), quotient(b,[-1,-1,1]), strict=True)]
    assert len(h) == 2*q-1 and h[-1] == 2 and math.gcd(*h) == 1
    assert sum(v*(1<<j) for j,v in enumerate(h)) == 2
    return h

primes = [3,5,7,11,13,17,19,23,29,31,37,41,43]
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

work = tempfile.TemporaryDirectory()
if nmod_poly is not None:
    def degrees(h, p):
        f = nmod_poly([v%p for v in h],p)
        return sorted(g.degree() for g,e in f.factor()[1] for _ in range(e))
    print("backend: FLINT", flush=True)
elif shutil.which("c++"):
    # Exact distinct-degree factorization. Compile fixed-prime loops so
    # their reductions can be vectorized without machine integer division.
    source = r'''
#include <vector>
#include <algorithm>
#include <numeric>
using V=std::vector<int>;
void trim(V& a){while(!a.empty()&&!a.back())a.pop_back();}
template<int P> struct Field{
 int inv[P]={};
 Field(){inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;}
 int red(int a){int r=a%P;return r<0?r+P:r;}
 void monic(V& a){if(!a.empty()){int t=inv[a.back()];for(int& c:a)c=c*t%P;}}
 V rem(V a,const V& b,V* quo=nullptr){
   int m=(int)b.size()-1;
   if(quo)quo->assign(std::max(0,(int)a.size()-m),0);
   for(int i=(int)a.size()-1;i>=m;i--){
     int t=red(a[i]); if(quo)(*quo)[i-m]=t;
     if(t)for(int j=0;j<m;j++)a[i-m+j]-=t*b[j];
   }
   if((int)a.size()>m)a.resize(m);
   for(int& v:a)v=red(v);
   trim(a);return a;
 }
 V gcd(V a,V b){
   while(!b.empty()){
     if(b.size()==1)return V{1};
     monic(b);V r=rem(std::move(a),b);a=std::move(b);b=std::move(r);
   }
   monic(a);return a;
 }
 V mul(const V& a,const V& b,const V& f){
   if(a.empty()||b.empty())return {};
   V r(a.size()+b.size()-1);
   for(unsigned i=0;i<a.size();i++)if(a[i])
     for(unsigned j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];
   return rem(std::move(r),f);
 }
 V frob(const V& v,const V& f){
   if(v.empty())return {};
   if(P<=7){
     V a((v.size()-1)*P+1);
     for(unsigned i=0;i<v.size();i++)a[P*i]=v[i];
     return rem(std::move(a),f);
   }
   V a=v;
   int bit=1;while(bit*2<=P)bit*=2;
   while((bit/=2)){a=mul(a,a,f);if(P&bit)a=mul(a,v,f);}
   return a;
 }
 int run(const int* h,int d,int* out){
   V f(h,h+d+1);monic(f);V der(d);
   for(int i=1;i<=d;i++)der[i-1]=i*f[i]%P;
   trim(der);if(gcd(f,der).size()>1)return -1;
   V v{0,1};int count=0;
   for(int k=1;2*k<(int)f.size();k++){
     v=frob(v,f);V a=v;if(a.size()<2)a.resize(2);a[1]=red(a[1]-1);trim(a);
     V g=gcd(f,a);int dg=(int)g.size()-1;
     if(dg){
       if(dg%k)return -2;
       for(int j=0;j<dg/k;j++)out[count++]=k;
       V q;if(!rem(f,g,&q).empty())return -2;
       f=std::move(q);v=rem(v,f);
     }
   }
   if(f.size()>1)out[count++]=(int)f.size()-1;
   return std::accumulate(out,out+count,0)==d?count:-2;
 }
};
extern "C" int ddf(int p,const int* h,int d,int* out){switch(p){
''' + "\n".join(f"case {p}: return Field<{p}>().run(h,d,out);" for p in primes) + "default:return -2;}}"
    src, lib = Path(work.name)/"ddf.cpp", Path(work.name)/"ddf.so"
    src.write_text(source)
    subprocess.run(["c++","-std=c++14","-O3","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
    fn = ctypes.CDLL(str(lib)).ddf
    ptr = ctypes.POINTER(ctypes.c_int)
    fn.argtypes = [ctypes.c_int,ptr,ctypes.c_int,ptr]
    fn.restype = ctypes.c_int
    def degrees(h,p):
        d = len(h)-1
        # Bounds the unreduced entries in both multiplication and division.
        assert (p*d+d+2)*p*p < 2**31
        A = (ctypes.c_int*(d+1))(*(v%p for v in h))
        B = (ctypes.c_int*d)()
        n = fn(p,A,d,B)
        if n == -1:
            return None
        assert n > 0 and sum(B[:n]) == d
        return B[:n]
    print("backend: compiled exact DDF", flush=True)
else:
    def degrees(h,p):
        X = sp.Symbol("t")
        f = sp.Poly.from_list(h[::-1],X,modulus=p)
        return sorted(g.degree() for g,e in f.factor_list()[1] for _ in range(e))
    print("backend: SymPy", flush=True)

start = time.monotonic()
settled, pending = [], []
for q in sp.primerange(7, 1000):
    if not sp.isprime(2*q-1):
        continue
    h = trace(q)
    d = len(h)-1
    tgt = 1 | (1<<d)
    poss = (1<<(d+1))-1
    cert = []
    for p in primes:
        ds = degrees(h,p)
        if ds is not None:
            ss = 1
            for j in ds:
                ss |= ss<<j
            if (poss & ss) != poss:
                poss &= ss
                cert.append((p,ds))
        if poss == tgt or time.monotonic()-start > 225:
            break
    if poss == tgt:
        settled.append(q)
        print("irreducible",q,(6*q-3,10*q),"degree",2*d,"certificate",cert,flush=True)
    else:
        pending.append(q)
        print("unresolved",q,"possible proper trace degrees",
              [j for j in range(1,d//2+1) if poss>>j&1],flush=True)
    if time.monotonic()-start > 225:
        break
print("settled parameters",settled,"unresolved",pending,flush=True)
work.cleanup()
```
