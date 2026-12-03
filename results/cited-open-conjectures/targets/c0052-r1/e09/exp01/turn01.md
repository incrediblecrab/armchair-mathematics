```python
import os, tempfile, time, importlib.util
work = tempfile.mkdtemp(prefix="schett_residues_")
src = r'''
from functools import lru_cache
from math import gcd, comb
from collections import Counter

@lru_cache(None)
def expand(v,r):
    # Coefficient of u^r in X^a Y^b Z^c, using X=x+uYZ cyclically.
    if r==0: return ((v,1),)
    if not any(v): return ()
    k=next(k for k in range(3) if v[k])
    w=list(v); w[k]-=1
    out={}
    for e,h in expand(tuple(w),r):
        f=list(e); f[k]+=1; out[tuple(f)]=h
    for j in range(3):
        if j!=k: w[j]+=1
    for e,h in expand(tuple(w),r-1):
        out[e]=out.get(e,0)+h
    return tuple(out.items())

def insert(F,r):
    out={}
    for v,h in F.items():
        for e,c in expand(v,r):
            out[e]=out.get(e,0)+h*c
    return out

def rows(F,N):
    n=N//2
    P=[[0]*(n-i+1) for i in range(n+1)]
    for (a,b,c),v in F.items():
        assert (a+b+c,a%2,b%2,c%2)==(N+1,(N+1)%2,N%2,N%2)
        P[a//2][b//2]+=v
    assert all(p==p[::-1] for p in P)
    return P

def lower(p,b):
    # On y^h z^k, (D^2+Euler)/2 gives shifts -2,0,+2 in h.
    d=len(p)-1
    c=[0]*(d+1)
    for j,v in enumerate(p):
        h,k=b+2*j,b+2*(d-j)
        if h>=2: c[j-1]+=h*(h-1)//2*v
        c[j]+=(h*k+h+k)*v
        if k>=2: c[j+1]+=k*(k-1)//2*v
    return c

def primitive(f):
    while f and not f[-1]: f.pop()
    if not f: return f
    g=gcd(*f)
    return [v//g for v in f] if g>1 else f

def rem(f,g):
    f=f.copy()
    b=g[-1]; ab=abs(b)
    while len(f)>=len(g):
        a=f[-1]; k=len(f)-len(g); h=gcd(a,b)
        m=ab//h; l=(a//h)*(1 if b>0 else -1)
        if m!=1: f=[x*m for x in f]
        for j in range(len(g)-1): f[k+j]-=l*g[j]
        f.pop()
        while f and not f[-1]: f.pop()
    return primitive(f)

def index(p,c):
    # V(-infinity)-V(+infinity); final degree is deg gcd(p,c).
    f=primitive(list(p)); g=rem(primitive(list(c)),f)
    jump=0
    while g:
        sf=1 if f[-1]>0 else -1
        sg=1 if g[-1]>0 else -1
        jump+=int((sf*sg)*(-1 if (len(f)-len(g))%2 else 1)<0)-int(sf*sg<0)
        f,g=g,[-x for x in rem(f,g)]
    return jump,len(f)-1

def sturm(p):
    return index(p,[j*p[j] for j in range(1,len(p))])

def examine(F,N,alpha,S,weight):
    P=rows(F,N)
    for i,p in enumerate(P):
        if not any(p): continue
        deg=len(p)-1
        assert p[0]>0
        S['rows']+=weight
        if deg==0: continue
        S['anchor_roots']+=deg*weight
        if i+1<len(P) and any(P[i+1]):
            e,g=index(p,P[i+1])
            S['adj_pairs']+=weight
            S['adj_common']+=g*weight
            if e!=deg-g: return ('adjacent',alpha,i,p,P[i+1],e,g)
        else:
            g=deg
        if g:
            e0,g0=sturm(p)
            if (e0,g0)!=(deg,0): return ('anchor',alpha,i,p,e0,g0)
        if i and any(P[i-1]):
            c=lower(P[i-1],N%2)
            e,g=index(p,c)
            S['lower_pairs']+=weight
            S['lower_strict']+=(deg-g)*weight
            S['lower_equal']+=g*weight
            if e!=g-deg: return ('lower',alpha,i,p,c,e,g)
    return None

def small(lo,hi):
    S=Counter(); fails={}; first={}
    def visit(F,N,a):
        if N>=lo:
            w=1 if N==1 else 2
            S['compositions']+=w
            f=examine(F,N,a,S,w)
            if f:
                k=f[0]; fails[k]=fails.get(k,0)+w
                first.setdefault(k,f)
        for r in range(1,hi-N+1): visit(insert(F,r),N+r,a+(r,))
    if lo==1: examine({(0,1,1):1},1,(1,),S,1); S['compositions']+=1
    # (r,...) and (1,r-1,...) agree since X=x+uYZ.
    for r in range(2,hi+1): visit(insert({(1,0,0):1},r),r,(r,))
    return dict(S),fails,first
'''
with open(os.path.join(work,"experiment.py"),"x") as f: f.write(src)
exec(src)
print("workspace",work,"flint",bool(importlib.util.find_spec("flint")),"gmpy2",bool(importlib.util.find_spec("gmpy2")),flush=True)
start=time.monotonic()
print("sizes 1..13:",small(1,13),"seconds",round(time.monotonic()-start,2))
```
