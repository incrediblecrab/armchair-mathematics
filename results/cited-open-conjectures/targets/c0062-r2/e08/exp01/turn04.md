```python
import ctypes as ct
import hashlib
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from functools import cache
from itertools import accumulate
from pathlib import Path

import numpy as np
from sympy import primitive_root

start = time.monotonic()
n, nodes = 15, 512
primes = (786433, 7340033)
assert math.prod(primes) > 2 * nodes * 2**31

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,) + r for i in range(min(n, cap), 0, -1) for r in parts(n-i, i))

@cache
def chi(l, rho):
    if not rho:
        return int(not l)
    L = len(l)
    beta = tuple(v+L-1-i for i, v in enumerate(l))
    ans = 0
    for i, b in enumerate(beta):
        c = b-rho[0]
        if c < 0 or c in beta:
            continue
        moved = sorted(beta[:i]+beta[i+1:]+(c,), reverse=True)
        nu = tuple(v-L+1+j for j, v in enumerate(moved) if v-L+1+j)
        sign = (-1)**sum(c < v < b for v in beta)
        ans += sign * chi(nu, rho[1:])
    return ans

desc = parts(n,n)
asc = desc[::-1]
M = len(asc)
z = np.array([math.prod(r**v * math.factorial(v) for r,v in Counter(l).items())
              for l in asc], dtype=np.int64)
X = np.array([[chi(l,r) for r in asc] for l in asc], dtype=np.int64)
assert np.array_equal(X.T @ X, np.diag(z))
def strict(l,m):
    return len(l)<len(m) and all(x>y for x,y in zip(accumulate(l),tuple(accumulate(m))[:-1]))
targets = [(M-1-i,M-1-j) for i,l in enumerate(desc) for j,m in enumerate(desc) if strict(l,m)]
ij = np.ascontiguousarray(targets, dtype=np.int32)
T = len(ij)
assert (M,T) == (176,9680)
print("character orthogonality exact;", M, "shapes and", T, "targets", flush=True)

cpp = r'''
#include <cstdint>
using U=uint32_t;
using V=uint64_t;
constexpr int M=176;
inline V dot(const U* x,const U* y,int n){
    V s=0;
    for(int i=0;i<n;++i) s+=V(x[i])*y[i];
    return s;
}
template<U p> U power(U x,U e){
    U a=1;
    while(e){
        if(e&1) a=V(a)*x%p;
        x=V(x)*x%p; e>>=1;
    }
    return a;
}
template<U p> U sub(U a,U b){return a>=b?a-b:a+p-b;}
template<U p> int gs(const U* X,const U* w,const U* c,const int32_t* ij,int N,U* out){
    U L[3][M][M],LD[M][M],weighted[M][M],trans[M][M],inv[M];
    for(int b=0;b<3;++b){
        for(int j=0;j<M;++j)
            for(int r=0;r<M;++r) weighted[j][r]=V(X[j*M+r])*w[b*M+r]%p;
        // The Schur Gram matrix is X diag(w) X^t. Its unit LDL^t
        // factors give s_i = sum_j L_ij P_j in increasing lex order.
        for(int i=0;i<M;++i){
            for(int j=0;j<=i;++j){
                U g=dot(X+i*M,weighted[j],M)%p;
                U d=sub<p>(g,dot(L[i==i?b:0][i],LD[j],j)%p);
                LD[i][j]=d;
                if(i==j){
                    if(!d) return 1+b*M+i;
                    inv[i]=power<p>(d,p-2);
                    L[b][i][i]=1;
                }else L[b][i][j]=V(d)*inv[j]%p;
            }
        }
        if(b){
            for(int i=0;i<M;++i)
                for(int j=0;j<=i;++j)
                    trans[j][i]=sub<p>(L[0][i][j],
                        dot(L[b][i]+j,trans[j]+j,i-j)%p);
            for(int h=0;h<N;++h){
                int i=ij[2*h],j=ij[2*h+1];
                out[(b-1)*N+h]=V(c[(b-1)*M+i])*trans[j][i]%p;
            }
        }
    }
    return 0;
}
extern "C" int run(U p,const U* X,const U* w,const U* c,const int32_t* ij,int N,U* out){
    return p==786433 ? gs<786433>(X,w,c,ij,N,out) : gs<7340033>(X,w,c,ij,N,out);
}
'''.replace("L[i==i?b:0][i]", "L[b][i]")

def evaluations(run,p):
    g = int(primitive_root(p))
    omega = pow(g,(p-1)//nodes,p)
    pts = np.array([g*pow(omega,j,p)%p for j in range(nodes)],dtype=np.int64)
    assert len(set(map(int,pts)))==nodes
    tp = [np.ones(nodes,dtype=np.int64)]
    for j in range(1,3*n+1):
        tp.append(tp[-1]*pts%p)
    hall = [None] + [np.array([pow((1-int(v))%p,-1,p) for v in tp[h]],dtype=np.int64)
                     for h in range(1,n+1)]
    f2 = [(1+x)%p for x in tp[:n+1]]
    f3 = [(1+x+x*x)%p for x in tp[:n+1]]
    weights = np.empty((nodes,3,M),dtype=np.uint32)
    cs = np.empty((nodes,2,M),dtype=np.uint32)
    for i,l in enumerate(asc):
        for b,f in enumerate((hall,f2,f3)):
            v = np.full(nodes,pow(int(z[i]),-1,p),dtype=np.int64)
            for h in l:
                v=v*f[h]%p
            weights[:,b,i]=v
        for b,k in enumerate((2,3)):
            v=np.ones(nodes,dtype=np.int64)
            for h,r in enumerate(l):
                for j in range(r):
                    arm,leg=r-j-1,sum(u>j for u in l[h+1:])
                    v=v*(1-tp[k*arm+leg+1])%p
            cs[:,b,i]=v
    xp = np.ascontiguousarray(X%p,dtype=np.uint32)
    out = np.empty((nodes,2,T),dtype=np.uint32)
    for s in range(nodes):
        rc=run(p,xp,weights[s],cs[s],ij,T,out[s])
        assert rc==0,(p,s,rc)
    print("finished all Gram systems mod",p,"elapsed",round(time.monotonic()-start,1),flush=True)
    return out,g,omega

rev = np.array([int(f"{j:09b}"[::-1],2) for j in range(nodes)])
def interpolate(v,g,w,p):
    a=np.ascontiguousarray(v[rev].T,dtype=np.int64)
    m=2
    while m<=nodes:
        root=pow(w,-nodes//m,p)
        tw=np.array([pow(root,h,p) for h in range(m//2)],dtype=np.int64)
        b=a.reshape(a.shape[0],-1,m)
        l=b[:,:,:m//2].copy()
        r=b[:,:,m//2:]*tw%p
        b[:,:,:m//2]=(l+r)%p
        b[:,:,m//2:]=(l-r)%p
        m*=2
    scale=np.array([pow(nodes,-1,p)*pow(g,-j,p)%p for j in range(nodes)],dtype=np.int64)
    return a*scale%p

with tempfile.TemporaryDirectory(prefix="gs15_") as tmp:
    so=Path(tmp)/"gs.so"
    subprocess.run([shutil.which("g++") or "clang++","-x","c++","-","-O3","-march=native",
                    "-std=c++17","-shared","-fPIC","-o",str(so)],input=cpp,text=True,check=True)
    run=ct.CDLL(str(so)).run
    au=np.ctypeslib.ndpointer(np.uint32,2,flags="C_CONTIGUOUS")
    ai=np.ctypeslib.ndpointer(np.int32,2,flags="C_CONTIGUOUS")
    run.argtypes=(ct.c_uint32,au,au,au,ai,ct.c_int,au)
    run.restype=ct.c_int
    vals=[evaluations(run,p) for p in primes]

expected=["84c347e3a8fdd8d2f0b11ddeeac22e932f8cb58d552217408a9e87ca7c06989f",
          "f4a01c244fe9b90f9b0ac2c77ac2517f6d621d7e905609375f1aeaa89c6b53c6"]
p,q=primes
for b,k in enumerate((2,3)):
    hh=hashlib.sha256()
    maxabs=deg=positive=holes=nonunitlo=nonunithi=0
    for lo in range(0,T,96):
        hi=min(T,lo+96)
        a,c=[interpolate(v[:,b,lo:hi],g,w,mod) for (v,g,w),mod in zip(vals,primes)]
        y=a+p*((c-a)*pow(p,-1,q)%q)
        y[y>p*q//2]-=p*q
        hh.update(np.ascontiguousarray(y,dtype="<i8").tobytes())
        maxabs=max(maxabs,int(np.abs(y).max()))
        for idx,row in enumerate(y,lo):
            nz=np.flatnonzero(row)
            D=int(nz[-1]); deg=max(deg,D)
            v=row[:D+1].tolist()
            for _ in range(n): v=list(accumulate(v))
            assert not any(v[-n:])
            v=v[:-n]
            first=next(j for j,x in enumerate(v) if x)
            assert min(v)>=0
            positive+=len(v)-v.count(0)
            holes+=v[first:].count(0)
            nonunitlo+=v[first]!=1
            nonunithi+=v[-1]!=1
            if idx==0 or (v[first]!=1 and nonunitlo==1):
                i,j=targets[idx]
                print("endpoint example",asc[i],asc[j],"k",k,"support",first,len(v)-1,
                      "endpoints",v[first],v[-1],flush=True)
    print("k",k,"digest",hh.hexdigest(),"agrees",hh.hexdigest()==expected[b],
          "max abs numerator coefficient",maxabs,"max numerator degree",deg,
          "positive, holes, nonunit low, nonunit high",positive,holes,nonunitlo,nonunithi,
          flush=True)
    assert hh.hexdigest()==expected[b]
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
