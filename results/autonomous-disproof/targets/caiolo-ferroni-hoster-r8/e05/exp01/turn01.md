```python
from itertools import product
from functools import cache
from math import comb, prod
from collections import Counter
import numpy as np

types = ("123", "145", "246", "356", "16", "25", "34")
cap = tuple(map(len, types))
masks = [sum(1 << (int(j)-1) for j in s) for s in types]
zero = (0,)*7

def simplex(n, k=7):
    if not k:
        yield ()
    else:
        for i in range(n+1):
            for tail in simplex(n-i, k-1):
                yield (i,)+tail

# Minimum vertex cover: after choosing slot vertices T, every copy
# with at least one neighbor outside T must also be in the cover.
cuts = [(t.bit_count(), [i for i,s in enumerate(masks) if s & ~t])
        for t in range(64)]
rank = {p: min(k + sum(p[i] for i in outside) for k,outside in cuts)
        for p in product(*(range(c+1) for c in cap))}
flats = sorted((p for p,r in rank.items()
                if all(rank[p[:i]+(v+1,)+p[i+1:]] > r
                       for i,v in enumerate(p) if v < cap[i])),
               key=rank.__getitem__)
assert flats[0] == zero and flats[-1] == cap and rank[cap] == 6
print("flat patterns by rank:", [sum(rank[p] == k for p in flats) for k in range(7)])

grid = list(simplex(5))
checks = [(0,1,2,3,4,5,6), (7,0,9,0,5,0,2), (1,)*7]
points = grid + checks
N = len(points)
assert len(grid) == 792

@cache
def choose_column(i, p, q):
    return np.array([comb(cap[i]+u[i]-p, q-p) for u in points], dtype=object)

@cache
def multiplicity(terms):
    if not terms:
        return 1
    return prod(choose_column(i,p,q) for i,p,q in terms)

# B H* = R, with R_st=(-x)^d and B_st=(-1)^d(1+...+x^d).
# Rows of H[p] are coefficients in x; columns are independent u values.
H = {}
@cache
def step(q,d):
    h = H[q]
    out = np.zeros((len(h)+d,N),dtype=object)
    for k in range(d+1):
        out[k:k+len(h)] += h
    return out if d % 2 else -out

for j in range(len(flats)-2,-1,-1):
    p = flats[j]
    r = rank[p]
    # R_{p,top} - B_{p,top} H_{top,top}, with H_{top,top}=1
    h = np.full((6-r,N), (-1)**(7-r), dtype=object)
    for q in flats[j+1:-1]:
        if not all(v <= w for v,w in zip(p,q)):
            continue
        d = rank[q]-r
        terms = tuple((i,v,w) for i,(v,w) in enumerate(zip(p,q))
                      if v < w < cap[i])
        assert sum(w-v for i,v,w in terms) <= d
        h += step(q,d)*multiplicity(terms)
    H[p] = h

h = H[zero]
assert np.array_equal(h,h[::-1])
a = h[0]
b = h[1]-5*a
c = h[2]-10*a-3*b
gvals = [tuple(map(int,t)) for t in zip(a,b,c)]
print("origin gamma, H* ascending:", gvals[0], list(h[:,0]))

# Coordinatewise Newton transform on a lower simplex. diff=True takes
# values to binomial-basis coefficients; diff=False is its exact inverse.
def transform(tab, diff):
    for i in range(7):
        old = tab
        tab = {}
        for v in old:
            n = v[i]
            pref,suff = v[:i],v[i+1:]
            tab[v] = sum(((-1 if diff and (n-k)%2 else 1)*comb(n,k)) *
                         old[pref+(k,)+suff] for k in range(n+1))
    return tab

gamma = [transform({u:g[k] for u,g in zip(grid,gvals)}, True) for k in range(3)]

def evaluate(u):
    v = [0,0,0]
    for t in grid:
        if all(i<=j for i,j in zip(t,u)):
            w = prod(comb(j,i) for i,j in zip(t,u) if i)
            for k in range(3):
                v[k] += w*gamma[k][t]
    return tuple(v)

for u,g in zip(checks,gvals[len(grid):]):
    assert evaluate(u) == g
    print("off-grid increments, gamma, D:", u,g,g[1]**2-4*g[0]*g[2])

grid10 = list(simplex(10))
assert len(grid10) == 19448
extended = [transform({u:col.get(u,0) for u in grid10},False) for col in gamma]
A,B,C = extended
Dvals = {u:B[u]**2-4*A[u]*C[u] for u in grid10}
D = transform(Dvals,True)
assert transform(D,False) == Dvals
for u in checks:
    g = evaluate(u)
    reconstructed = sum(v*prod(comb(j,i) for j,i in zip(u,t) if i)
                        for t,v in D.items() if v and all(i<=j for i,j in zip(t,u)))
    assert reconstructed == g[1]**2-4*g[0]*g[2]

def stats(col):
    vals = list(col.values())
    return dict(negative=sum(v<0 for v in vals),zero=vals.count(0),
                positive=sum(v>0 for v in vals),least_positive=min(v for v in vals if v>0),
                maximum=max(vals),constant=col[zero])

for label,col in zip(("a","b","c","D"),gamma+[D]):
    print(label,stats(col))
print("D nonzero coefficients by degree:",sorted(Counter(sum(u) for u,v in D.items() if v).items()))
print("D unit-index coefficients in type order:",
      [D[tuple(int(i==j) for j in range(7))] for i in range(7)])

if min(D.values()) < 0:
    import random
    rng = random.Random(7303)
    candidates = grid10 + [tuple(rng.choice((0,1,2,5,12,39,200,1000)) for _ in range(7))
                           for _ in range(1000)]
    for u in candidates:
        aa,bb,cc = (A[u],B[u],C[u]) if u in A else evaluate(u)
        disc = bb*bb-4*aa*cc
        if disc < 0:
            print("HIT: sizes, gamma, D:",tuple(n+k for n,k in zip(cap,u)),(aa,bb,cc),disc)
            break
    else:
        print("No negative D at",len(candidates),"tested vectors.")
    for den in (2,4,8):
        sep = {u: -den**2*gamma[0][u]+den*gamma[1][u]-gamma[2][u] for u in grid}
        print("separator -1/"+str(den), "minimum Newton coefficient, constant:", min(sep.values()),sep[zero])
```
