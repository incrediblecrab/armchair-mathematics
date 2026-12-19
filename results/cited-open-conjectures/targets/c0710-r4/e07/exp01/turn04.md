```python
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt
from collections import Counter
import sympy as sp

# Look for a second descent that is not already implied by a classified
# quartet. Parameterize three of the five squares by lines through (1,1)
# on their conic. Each remaining square then requires a binary quartic
# to be a square. If both quartics split into rational quadratic factors,
# cross-pairing factors gives new elliptic curves, not just the old quartets.
u = sp.symbols("u")
bits = int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
four=set()
j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1: continue
        A,B=b*(d-c),c*(d-b)
        k=(d-b-c)**2
        if k:
            n=(k*k-16*A*B)**2
            e=16*k*(k+4*A)*(k+4*B)
            if n and 4*n!=k*e: continue
        if bits>>j&1: four.add((b,c,d))
        j+=1
assert j==499 and len(four)==231
def classified(S):
    for T in combinations(S,4):
        h=T[0]; g=gcd(*(i-h for i in T[1:]))
        if tuple((i-h)//g for i in T[1:]) in four: return True
    return False

def square(n):
    return n>=0 and isqrt(n)**2==n
def split_at(T,d):
    # At t=-1/(d-a), the two normalized roots generate the compositum
    # of at most two quadratic fields. An orbit of degree <=2 is exactly
    # the criterion for the quartic to split over Q into two quadratics.
    return any(square((d-i)*(d-j)) for i,j in combinations(T,2))
def setups(S):
    ans=[]
    for T in combinations(S,3):
        i,j=(d for d in S if d not in T)
        if split_at(T,i) and split_at(T,j): ans.append((T,i,j))
    return ans
top=[
(0,1,4,10,14),(0,3,4,10,13),(0,1,2,12,13),(0,1,6,12,13),
(0,1,4,11,14),(0,1,2,11,15),(0,1,4,12,13),(0,1,5,11,12),
(0,1,5,11,15),(0,1,11,12,15),(0,1,2,11,12),(0,1,5,12,13),
(0,2,11,12,15),(0,3,4,10,15),(0,3,4,10,14),(0,1,6,11,12),
(0,2,5,12,15),(0,1,10,11,14)]
allset={}
hist=Counter()
for r in combinations(range(1,19),4):
    S=(0,)+r
    if classified(S): continue
    L=setups(S)
    hist[len(L)]+=1
    if L: allset[S]=L
print("Among five-patterns not already classified: number of double-split setups -> patterns",sorted(hist.items()))
print("High-coverage reflection representatives with setups:",[(S,allset[S]) for S in top if S in allset],flush=True)

# For each double split, use primitive quadratic factors Q1, Q2 and
# Q3, Q4. If Q1(U,V) has squareclass D1 for primitive (U,V), any prime
# in D1 divides the content of f or Res(Q1,Q2). The same holds for D3.
# Local tests below use the joint D1,D3 and BOTH charts on P^1.
def coeffs(p):
    return tuple(int(k) for k in sp.Poly(p,u).all_coeffs())
@lru_cache(None)
def splits(b,c,d):
    f=(b*u*u-c)**2+4*d*u*(u-1)*(c-b*u)
    content,fac=sp.factor_list(f)
    polys=[p for p,n in fac for _ in range(n)]
    ans=set()
    for k in range(1,len(polys)):
        for I in combinations(range(len(polys)),k):
            P=sp.prod(polys[i] for i in I)
            if sp.degree(P,u)!=2: continue
            Q=sp.prod(polys[i] for i in range(len(polys)) if i not in I)
            p,q=sorted((coeffs(P),coeffs(Q)))
            ans.add((int(content),p,q))
    assert ans
    return tuple(sorted(ans))

def res(P,Q):
    a,b,c=P;d,e,f=Q
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
def disc(P):
    a,b,c=P;return b*b-4*a*c
@lru_cache(None)
def divisorsfs(z):
    ds=[1]
    for p in sp.factorint(abs(z)):
        ds += [int(p)*d for d in ds]
    return tuple(ds+[-d for d in ds])
def val(P,U,V):
    a,b,c=P; return a*U*U+b*U*V+c*V*V
@lru_cache(None)
def mask(P,D,p,m):
    sq={x*x%m for x in range(m)}
    points=[(x,1) for x in range(m)]+[(1,x) for x in range(0,m,p)]
    z=0
    for i,(U,V) in enumerate(points):
        if D*val(P,U,V)%m in sq: z|=1<<i
    return z
def sf(z):
    a=1 if z>0 else -1
    for p,n in sp.factorint(abs(z)).items():
        if n%2: a*=int(p)
    return a
def twist_options(setup):
    T,i,j=setup; a=T[0]; b,c=(s-a for s in T[1:])
    for C,P,Q in splits(b,c,i-a):
        for E,R,S in splits(b,c,j-a):
            ds=divisorsfs(C*res(P,Q)); es=divisorsfs(E*res(R,S))
            mods=[(2,64),(3,27),(5,25),(7,49),(11,11),(13,13),(17,17),(19,19),(23,23),(29,29),(31,31),(37,37),(41,41),(43,43)]
            def options(P,Q,C,ds):
                out={}
                for D in ds:
                    v=tuple(mask(P,D,p,m)&mask(Q,sf(C*D),p,m) for p,m in mods)
                    if all(v): out[D]=v
                return out
            X,Y=options(P,Q,C,ds),options(R,S,E,es)
            pairs=[(D,H) for D,v in X.items() for H,w in Y.items() if all(a&b for a,b in zip(v,w))]
            yield (C,P,Q,E,R,S),tuple(pairs)

# Include lower-frequency examples if the very top ones do not double-split.
def canon(S):
    return min(S,tuple(S[-1]-v for v in S[::-1]))
selected=list(dict.fromkeys([S for S in top if S in allset]+
    [S for S in sorted(allset,key=lambda S:(S[-1],sum(S),S)) if S==canon(S)][:24]))
for S in selected[:28]:
    best=None
    for setup in allset[S]:
        for forms,pairs in twist_options(setup):
            item=(len(pairs),setup,forms,pairs)
            if best is None or item<best: best=item
    count,setup,forms,pairs=best
    print("S",S,"anchors/extras",setup,"twists",count,"(content,Q1,Q2,content,Q3,Q4)",forms,"(D1,D3)",pairs,flush=True)
```
