```python
from pathlib import Path
import sys, shutil, importlib.util
work=Path("/tmp/g35-shapes-w6dnc404")
sys.path.insert(0,str(work))
code=r'''
from g import *
from itertools import permutations
from functools import cmp_to_key
from bisect import bisect_left

@lru_cache(None)
def tabs(lam,w):
    # A column is a bit mask, bit i for letter i. Columns in diagram order.
    if not w: return ((),) if not lam else ()
    bit=1<<(len(w)-1)
    if w[-1]==0: return tabs(lam,w[:-1])
    out=[]
    for s in strip(lam,w[-1]):
        if len(s)>sum(x>0 for x in w[:-1]): continue
        adds=[0]*lam[0]
        for j,L in enumerate(lam):
            for i in range(s[j] if j<len(s) else 0,L): adds[i]=bit
        for T in tabs(s,w[:-1]):
            out.append(tuple(x+(T[i] if i<len(T) else 0) for i,x in enumerate(adds)))
    return tuple(out)
bits=[tuple(j for j in range(7) if a>>j&1) for a in range(128)]
# Sort equal-length minors lexicographically, never by the numerical mask alone.
key=[(-len(x),x) for x in bits]
def canonical(T): return tuple(sorted(T,key=key.__getitem__))
def parity(v):
    return -1 if sum(a>b for i,a in enumerate(v) for b in v[i+1:])%2 else 1
@lru_cache(None)
def pair(a,b):
    A,B=bits[a],bits[b]
    i=next((k for k,(x,y) in enumerate(zip(A,B)) if x>y),None)
    if i is None: return None
    t=A[i:]+B[:i+1]; u=len(A)-i
    res=Counter()
    for I in combinations(range(len(t)),u):
        if I==tuple(range(u)): continue
        J=tuple(j for j in range(len(t)) if j not in I)
        C=A[:i]+tuple(t[j] for j in I); D=tuple(t[j] for j in J)+B[i+1:]
        if len(set(C))!=len(C) or len(set(D))!=len(D): continue
        v=canonical((sum(1<<j for j in C),sum(1<<j for j in D)))
        res[v]-=parity(I+J)*parity(C)*parity(D)
    return tuple((v,c) for v,c in res.items() if c)
@lru_cache(None)
def straighten(T):
    for i,(a,b) in enumerate(zip(T,T[1:])):
        p=pair(a,b)
        if p is not None:
            res=Counter()
            for v,c in p:
                for U,d in straighten(canonical(T[:i]+v+T[i+2:])):
                    res[U]+=c*d
            return tuple((U,c) for U,c in res.items() if c)
    return ((T,1),)
swaps=tuple((tuple(([1,0] if a else [0,1])+([3,2] if b else [2,3])+[4]),a,b)
            for a,b in product(range(2),repeat=2))
@lru_cache(None)
def subst(p):
    M=[]; S=[]
    for v in bits[:1<<len(p)]:
        u=tuple(p[i] for i in v)
        M.append(sum(1<<i for i in u) if len(set(u))==len(u) else 0)
        S.append(parity(u))
    return M,S
def image(T,p):
    m,s=subst(p)
    U=tuple(map(m.__getitem__,T))
    if 0 in U: return ()
    e=1
    for a in T: e*=s[a]
    return tuple((V,c*e) for V,c in straighten(canonical(U)))
def canonical_weight(w): return w[0]<=w[1] and w[2]<=w[3]
def clearshape():
    straighten.cache_clear()
    tabs.cache_clear()
'''
(work/"tab.py").write_text(code)
from tab import *
import numpy as np, sympy as sp
from random import Random
rng=Random(81)
X=sp.Matrix(5,5,[rng.randrange(-7,8) for i in range(25)])
det={i:int(X[:len(bits[i]),list(bits[i])].det()) for i in range(1,32)}
from math import prod
checks=0
for a,b in product(range(1,32),repeat=2):
    if (a,b)!=canonical((a,b)): continue
    for V,c in straighten((a,b)):
        assert pair(*V) is None
    assert det[a]*det[b]==sum(c*prod(det[i] for i in U) for U,c in straighten((a,b)))
    checks+=1
print("checked straightening on",checks,"ordered pairs")
for L in [(11,4,1),(12,5,2),(6,4,3,2,1)]:
    N=sum(L)
    ds=[]
    for e in range(3):
        W=[w for w in weights(N,e) if canonical_weight(w)]
        ds.append(sum(len(tabs(L,w)) for w in W))
        assert ds[-1]==sum(dim(L,w) for w in W)
    print(L,"source sizes using one representative per weight orbit",ds)
    clearshape()
print("tools",[(x,shutil.which(x)) for x in ("g++","sage","Singular")],
      "flint",bool(importlib.util.find_spec("flint")))
```
