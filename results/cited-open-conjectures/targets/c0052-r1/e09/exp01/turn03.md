```python
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic
from ctypes.util import find_library
from shutil import which

@lru_cache(None)
def expand(v,r):
    if not r: return ((v,1),)
    if not any(v): return ()
    k=next(i for i,x in enumerate(v) if x)
    w=list(v); w[k]-=1
    out={}
    for e,h in expand(tuple(w),r):
        z=list(e); z[k]+=1; out[tuple(z)]=h
    for j in range(3): w[j]+=int(k!=j)
    for e,h in expand(tuple(w),r-1): out[e]=out.get(e,0)+h
    return tuple(out.items())

def insert(F,r):
    out={}
    for v,h in F.items():
        for e,c in expand(v,r): out[e]=out.get(e,0)+c*h
    return out

def rows(F,N):
    P=[[0]*(N//2-i+1) for i in range(N//2+1)]
    for (a,b,c),v in F.items():
        assert (a+b+c,a%2,b%2,c%2)==(N+1,(N+1)%2,N%2,N%2)
        P[a//2][b//2]+=v
    assert all(p==p[::-1] for p in P)
    return P

def lower(p,b):
    d=len(p)-1; out=[0]*(d+1)
    for j,v in enumerate(p):
        h,k=b+2*j,b+2*(d-j)
        if h>=2: out[j-1]+=h*(h-1)//2*v
        out[j]+=(h*k+h+k)*v
        if k>=2: out[j+1]+=k*(k-1)//2*v
    return out

def prim(f):
    while f and not f[-1]: f.pop()
    if not f: return []
    c=gcd(*f)
    return [v//c for v in f] if c>1 else f

def rem(f,g):
    f=f.copy()
    b=g[-1]
    while len(f)>=len(g):
        a=f[-1]; h=gcd(a,b); k=len(f)-len(g)
        u=abs(b)//h; v=(a//h)*(1 if b>0 else -1)
        if u!=1: f=[x*u for x in f]
        for j in range(len(g)-1): f[k+j]-=v*g[j]
        f.pop()
        while f and not f[-1]: f.pop()
    return prim(f)

def index(p,c):
    f=prim(list(p)); g=rem(prim(list(c)),f); e=0
    while g:
        s=1 if f[-1]*g[-1]>0 else -1
        e+=int(s*(-1 if (len(f)-len(g))%2 else 1)<0)-int(s<0)
        f,g=g,[-x for x in rem(f,g)]
    return e,len(f)-1

def sturm(p): return index(p,[j*p[j] for j in range(1,len(p))])

S=Counter(); failures=Counter(); first={}
def test(F,N,alpha,w):
    P=rows(F,N); S["compositions"]+=w
    def fail(kind,i,data):
        failures[kind]+=w
        if kind not in first:
            out=rows(insert(F,2),N+2)[i]
            first[kind]=(alpha,i,data,out,sturm(out))
    for i,p in enumerate(P):
        if not any(p): continue
        d=len(p)-1; S["rows"]+=w
        assert p[0]>0
        if not d: continue
        S["anchor_roots"]+=d*w
        if i+1<len(P) and any(P[i+1]):
            e,g=index(p,P[i+1])
            S["adjacent_pairs"]+=w; S["adjacent_common"]+=w*g
            if e!=d-g: fail("adjacent",i,(e,g))
        else: g=d
        if g and sturm(p)!=(d,0): fail("anchor",i,sturm(p))
        if i and any(P[i-1]):
            c=lower(P[i-1],N%2)
            e,g=index(p,c)
            S["lower_pairs"]+=w; S["lower_common"]+=w*g
            if e!=g-d: fail("lower",i,(e,g))
            else: S["lower_strict_residues"]+=(d-g)*w

start=monotonic()
def visit(F,N,a):
    test(F,N,a,2)
    for r in range(1,18-N): visit(insert(F,r),N+r,a+(r,))

test({(0,1,1):1},1,(1,),1)
for r in range(2,18): visit(insert({(1,0,0):1},r),r,(r,))
print("sizes 1..17",dict(S),"failures",dict(failures),first,"seconds",round(monotonic()-start,2))
F=insert({(1,0,0):1},8); P=rows(F,8); p=P[1]; c=lower(P[0],0)
out=rows(insert(F,2),10)[1]
print("(8), i=1: P0,P1,P2",P[:3],"lower",c,"positive-scaled remainder",rem(c,p),
      "indices adjacent/lower",index(p,P[2]),index(p,c),"sum",out,"Sturm",sturm(out))
print("arithmetic libraries",{k:find_library(k) for k in ("gmp","gmpxx","mpfr","flint","arb")},
      "compilers",[k for k in ("g++","gcc") if which(k)])
```
