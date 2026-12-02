```python
from itertools import product, permutations
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb
import numpy as np
import sympy as sp

def neighborhoods(q):
    return [tuple(2*i+b for i,b in zip(parts,bits))
            for omit in range(q)
            for parts in [tuple(i for i in range(q) if i != omit)]
            for bits in product(range(2), repeat=q-1)]

def pair_rows(q, k):
    shells = [[(a,b) for a in range(j+1) for b in range(j+1)
               if max(a,b) == j] for j in range(k+1)]
    def walk(left, budget, row):
        if not left:
            yield row
            return
        for j in range(budget+1):
            for p in shells[j]:
                yield from walk(left-1, budget-j, row+p)
    return np.array(list(walk(q,k,())), dtype=np.int64)

@lru_cache(None)
def weights(q, k):
    x = pair_rows(q,k)
    return np.array([k+1-x[:,F].sum(axis=1) for F in neighborhoods(q)])

def count(q, faces, k):
    W = weights(q,k)
    if W.shape[1]*(k+1)**len(faces) < 2**63:
        v = np.ones(W.shape[1], dtype=np.int64)
    else:
        v = np.ones(W.shape[1], dtype=object)
    for f in faces:
        v *= W[f]
    return int(v.sum())

def extract(L, d, s):
    h = tuple(sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
              for i in range(len(L)))
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(comb(s-2*a,i-a)*v for a,v in enumerate(g)))
    return h, tuple(g)

z = sp.Symbol("z")
@lru_cache(None)
def nonreal(g):
    p = sp.Poly.from_list(list(reversed(g)),z)
    return p.degree()-sum(mult for _,mult in p.intervals())

q = 3
F = neighborhoods(q)
idx = {f:i for i,f in enumerate(F)}
maps = []
for pi in permutations(range(q)):
    for flip in product(range(2), repeat=q):
        def vertex(v):
            i,b = divmod(v,2)
            return 2*pi[i]+(b^flip[i])
        maps.append([idx[tuple(sorted(map(vertex,f)))] for f in F])

unseen = set(range(1 << len(F)))
stats = defaultdict(list)
bad, nr = [], []
while unseen:
    mask = min(unseen)
    A = tuple(i for i in range(len(F)) if mask >> i & 1)
    orbit = {sum(1 << perm[i] for i in A) for perm in maps}
    assert orbit <= unseen
    unseen -= orbit
    n = len(A)
    d, s = 2*q+n, q+n
    L = tuple(count(q,A,k) for k in range(s//2+1))
    h,g = extract(L,d,s)
    r = nonreal(g)
    stats[n].append((len(orbit),g,r))
    if min(g)<0:
        bad.append((A,L,g))
    if r:
        nr.append((A,g,r))

assert sum(o for data in stats.values() for o,_,_ in data) == 4096
print("Indexing: core parts (0,1),(2,3),(4,5); ordered neighborhoods:",F)
print("n labeled orbits distinct_gamma zeros_labeled negative_labeled nonreal_labeled min_top max_top")
for n,data in sorted(stats.items()):
    assert sum(o for o,_,_ in data) == comb(12,n)
    print(n, sum(o for o,_,_ in data), len(data), len({g for _,g,_ in data}),
          sum(o for o,g,_ in data if 0 in g), sum(o for o,g,_ in data if min(g)<0),
          sum(o for o,g,r in data if r), min(g[-1] for _,g,_ in data),
          max(g[-1] for _,g,_ in data))
print("Negative representatives:",bad[:5])
print("Nonreal representatives (first 10):",nr[:10])

A = (0,1,3,4,6,10)
d,s = 2*q+len(A),q+len(A)
L = tuple(count(q,A,k) for k in range(d+1))
h,g = extract(L,d,s)
assert h[s+1:] == (0,)*(d-s) and h[:s+1] == h[:s+1][::-1]
print("Asymmetric full check: faces",A,"d,s",d,s,"L",L,"h*",h[:s+1],"gamma",g)
```
