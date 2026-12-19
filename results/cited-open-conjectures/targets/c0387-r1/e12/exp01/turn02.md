```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np
import sympy as sp

def setup(q):
    F = [tuple(2*i+b for i,b in zip(I,B)) for o in range(q)
         for I in [tuple(i for i in range(q) if i != o)]
         for B in product(range(2),repeat=q-1)]
    idx = {f:i for i,f in enumerate(F)}
    group = []
    for p in permutations(range(q)):
        for b in product(range(2),repeat=q):
            V = [2*p[i]+(a^b[i]) for i in range(q) for a in range(2)]
            group.append(tuple(idx[tuple(sorted(V[v] for v in f))] for f in F))
    return F, group

@lru_cache(None)
def core(q,k):
    if q == 0:
        return [()]
    return [(u,v)+row for j in range(k+1)
            for u,v in ([(j,v) for v in range(j+1)]+[(u,j) for u in range(j)])
            for row in core(q-1,k-j)]

def gamma(q,A,W):
    n = len(A)
    d,s = 2*q+n,q+n
    L = []
    for k in range(s//2+1):
        w = W[k]
        assert w.shape[1]*(k+1)**n < 2**63
        v = np.ones(w.shape[1],dtype=np.int64)
        for f in A:
            v *= w[f]
        L.append(int(v.sum()))
    g = []
    for i in range(len(L)):
        h = sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
        g.append(h-sum(comb(s-2*a,i-a)*x for a,x in enumerate(g)))
    return tuple(g)

z = sp.Symbol('z')
@lru_cache(None)
def ncomplex(g):
    p = sp.Poly.from_list(list(g[::-1]),z)
    return p.degree()-sum(m for _,m in p.intervals())

for q,nmax in [(3,9),(4,5)]:
    F,G = setup(q)
    W = []
    for k in range((q+nmax)//2+1):
        x = np.array(core(q,k),dtype=np.int64)
        W.append(np.array([k+1-x[:,f].sum(axis=1) for f in F]))
    print("q =",q,"face order =",F)
    print("n labeled orbits distinct_gamma zeros_labeled neg_labeled nonreal_labeled min_top max_top")
    reps = [()]
    nonreal_examples = []
    for n in range(nmax+1):
        if n:
            pending = {tuple(sorted(a+(j,))) for a in reps for j in range(len(F))}
        else:
            pending = {()}
        records = []
        reps = []
        while pending:
            A = pending.pop()
            orbit = {tuple(sorted(p[j] for j in A)) for p in G}
            pending.difference_update(orbit)
            A = min(orbit)
            reps.append(A)
            g = gamma(q,A,W)
            r = ncomplex(g)
            records.append((len(orbit),g,r))
            if min(g)<0:
                print("NEGATIVE",q,A,g)
            if r and len(nonreal_examples)<10:
                nonreal_examples.append((A,g,r))
        labeled = sum(o for o,g,r in records)
        assert labeled == comb(len(F)+n-1,n)
        print(n,labeled,len(reps),len({g for o,g,r in records}),
              sum(o for o,g,r in records if 0 in g),
              sum(o for o,g,r in records if min(g)<0),
              sum(o for o,g,r in records if r),
              min(g[-1] for o,g,r in records),max(g[-1] for o,g,r in records),flush=True)
    print("First non-real-rooted examples:",nonreal_examples)
    A = (0,0,1,4,4,6,9,10,11) if q==3 else (0,0,9,19,31)
    print("Reproducible mixed-omission repeated example:",A,gamma(q,A,W))
```

