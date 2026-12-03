```python
from math import comb, gcd
from collections import Counter
from functools import lru_cache
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def marker(l,r):
    p = Counter({(0,0,0,0):1})
    for u in range(l+1): p[1,0,0,u] += 1
    for v in range(r+1): p[0,1,v,0] += 1
    for u in range(l+1):
        for v in range(r+1):
            p[1,1,v,u] += 1
            p[1,1,v+1,u+1] += 1
    return p

P = [marker(1,0),marker(0,1),marker(1,1)]
def extend(A,h):
    sizes = tuple(max(m[d] for m in P[h]) for d in range(4))
    B = np.zeros(tuple(n+d for n,d in zip(A.shape,sizes)),dtype=np.int64)
    for m,coef in P[h].items():
        B[tuple(slice(k,k+n) for k,n in zip(m,A.shape))] += coef*A
    return B

# H(N,d,e;v) = sum_{|S|=e} (1+v)^|S intersect [d]|.
@lru_cache(None)
def H(N,d,e):
    return tuple(C(d,r)*C(N-r,e-r) for r in range(min(d,e)+1))

# Exact arbitrary-N candidate factorizations on the faces b=0 and a=0.
# Each represents [s^i t^j]P as X(z)Y(w)Z(zw).
def face(abc,i,j):
    a,b,c=abc
    N=sum(abc)
    if b==0:
        X,Y,Z = H(N,N,i),H(N,b+c,j),H(N,j,i)
        X = tuple(C(i,r) for r in range(i+1))
    else:
        X,Y,Z = H(N,a+c,i),tuple(C(j,r) for r in range(j+1)),H(N,i,j)
    V=np.zeros((len(Y)+len(Z)-1,len(X)+len(Z)-1),dtype=np.int64)
    B=np.outer(Y,X)
    for h,v in enumerate(Z):
        V[h:h+len(Y),h:h+len(X)] += v*B
    return V

def primitive(f):
    g=gcd(*f)
    return [v//g for v in f] if g>1 else f

# Sturm over Z in ascending coefficient order. Pseudodivision uses a
# positive multiple of each dividend, so all Sturm signs are preserved.
def negrem(f,g):
    r=list(f)
    while len(r)>=len(g):
        a,b=r[-1],g[-1]
        d=gcd(a,b)
        m,n=abs(b)//d,(a//d)*(1 if b>0 else -1)
        off=len(r)-len(g)
        r=[v*m for v in r]
        for j,v in enumerate(g): r[off+j]-=n*v
        while r and r[-1]==0: r.pop()
        if r: r=primitive(r)
    return [-v for v in r]

@lru_cache(maxsize=200000)
def allreal(p):
    if len(p)<=2: return True
    f=list(p)
    g=primitive([j*f[j] for j in range(1,len(f))])
    plus=[]; minus=[]
    for h in (f,g):
        plus.append(h[-1]>0)
        minus.append((h[-1] if len(h)%2 else -h[-1])>0)
    while True:
        r=negrem(f,g)
        if not r: break
        f,g=g,r
        plus.append(g[-1]>0)
        minus.append((g[-1] if len(g)%2 else -g[-1])>0)
    variations=lambda v:sum(a!=b for a,b in zip(v,v[1:]))
    distinct=variations(minus)-variations(plus)
    return distinct == len(p)-len(g) and (len(g)==1 or allreal(tuple(g)))

def residual(row):
    p=primitive(row)
    while len(p)>1:
        q=[p[0]]
        for v in p[1:-1]: q.append(v-q[-1])
        if q[-1]!=p[-1]: break
        p=q
    t=tuple(p)
    return min(t,t[::-1])

assert allreal((1,2,1)) and not allreal((1,1,1))
assert allreal((4,12,13,6,1)) and not allreal((1,2,3,2,1))

limit=10
assert 13**limit<2**63
stats=Counter()
bad={}
def visit(A,abc,first):
    a,b,c=abc; N=sum(abc)
    for i in range(N+1):
        for j in range(N+1):
            if a==0 or b==0:
                V=face(abc,i,j); n,m=V.shape
                block=A[i,j]
                assert np.array_equal(block[:n,:m],V)
                assert not block[n:,:].any() and not block[:,m:].any()
                stats["face bivariate identities"]+=1
                continue
            for k,raw in enumerate(A[i,j]):
                idx=np.flatnonzero(raw)
                if not idx.size: continue
                lo,hi=int(idx[0]),int(idx[-1])
                row=raw[lo:hi+1].tolist()
                assert 0 not in row
                stats["mixed rows"]+=1
                degree=len(row)-1
                ulc=all(row[r]**2*r*(degree-r) >=
                        row[r-1]*row[r+1]*(r+1)*(degree-r+1)
                        for r in range(1,degree))
                if not ulc:
                    stats["not ULC"]+=1
                    if "ULC" not in bad or N<sum(bad["ULC"][0]):
                        bad["ULC"]=(abc,(i,j,k),lo,row)
                p=residual(row)
                if not allreal(p):
                    stats["not real-rooted"]+=1
                    if "RR" not in bad or N<sum(bad["RR"][0]):
                        bad["RR"]=(abc,(i,j,k),lo,row,p)
    if N<limit:
        for h in range(first,3):
            v=list(abc); v[h]+=1
            visit(extend(A,h),tuple(v),h)
visit(np.ones((1,1,1,1),dtype=np.int64),(0,0,0),0)
print("N <=",limit,dict(stats))
print("first failures of stronger criteria (not by themselves counterexamples):",bad)
print("Sturm cache",allreal.cache_info())
```
