```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np
from sympy import Matrix

def monomials(d):
    return np.array([[t.count(i) for i in range(5)]
                     for t in combinations_with_replacement(range(5), d)], dtype=int)

U = monomials(3)
omega = sorted((tuple(u) for u in U if 3 not in u[1:4]), reverse=True)
for r in (11, 10):
    t = omega[r-4]
    print("r, allowed tuple, H', rank cap:", r, t, t @ np.array([27,9,3,1,0]), 35-r)

# z^3=z+1; represent z^e by its three ternary coefficients.
Z = []
v = (1,0,0)
for _ in range(13):
    Z.append(v)
    a,b,c = v
    v = (c,(a+c)%3,b)
assert v == Z[0] and len(set(Z)) == 13

# Tabulate the F3-rank of every subset of powers of z via annihilating planes.
rank = np.full(1<<13, 3, dtype=np.int8)
for n in Z:
    mask = sum(1<<e for e,w in enumerate(Z) if sum(a*b for a,b in zip(n,w))%3 == 0)
    s = mask
    while s:
        rank[s] = 2
        s = (s-1)&mask
rank[0] = 0
for e in range(13):
    rank[1<<e] = 1

# Normalize the first two seed exponents to zero by projective scaling
# and orbit translation. Keep one seed per triple of distinct cosets.
P = np.array([(0,0,*p) for p in product(range(13),repeat=3)
              if all(p < tuple(k*x%13 for x in p) for k in (3,9))],dtype=int)
assert len(P) == 732
def seed_masks(M):
    return np.left_shift(1,(P @ M.T)%13)
cubic_masks, linear_masks = seed_masks(U), seed_masks(np.eye(5,dtype=int))

# Affine changes of weights and coordinate permutations preserve the family.
def key(A):
    return min(tuple(sorted((x-a)*pow((b-a)%13,-1,13)%13 for x in A))
               for a in set(A) for b in set(A) if a != b)
def anchored(A):
    t = list(A)
    t.remove(0)
    t.remove(1)
    return (0,1,*t)
weights = sorted({anchored(key((0,1,*t)))
                  for t in combinations_with_replacement(range(13),3)},
                 key=lambda A: (not {0,1,3,9}.issubset(A),-len(set(A)),A))

def groups(w):
    return [np.flatnonzero(w==q) for q in sorted(set(w))]
def ranks_by_seed(gs, masks):
    return sum(rank[np.bitwise_or.reduce(masks[:,g],axis=1)].astype(int) for g in gs)

# The 13-point orbit based at [1:1:1:1:1] has all within-weight
# binomials as its cubic kernel. Test every coordinate-support torus.
# Every other single-orbit kernel is a diagonal translate of this one.
def single_orbit_curve(gs):
    for support in range(1,32):
        s = [i for i in range(5) if support>>i&1]
        if len(s)<2:
            continue
        active = (U[:,s].sum(axis=1)==3)
        if any(active[g].any() and not active[g].all() for g in gs):
            continue
        diffs = [list(U[i,s]-U[g[0],s]) for g in gs if active[g[0]] for i in g[1:]]
        rho = Matrix(diffs).rank() if diffs else 0
        if rho<len(s)-1:
            return True
    return False

hist, low, surviving = Counter(), Counter(), Counter()
survivor_rows = []
for A in weights:
    w = np.array(A)
    gs = groups((U@w)%13)
    cr = ranks_by_seed(gs,cubic_masks)
    h1 = ranks_by_seed(groups(w),linear_masks)
    hist.update(map(int,cr))
    bad_orbit = single_orbit_curve(gs) if cr.min()<=25 else False
    row = Counter()
    for c,h in zip(cr,h1):
        if c<=25:
            reason = ("single-orbit curve" if bad_orbit else
                      "39 points in a hyperplane" if h<5 else "needs full kernel")
            low[len(set(A)),reason] += 1
            if reason == "needs full kernel":
                row[int(c)] += 1
                surviving[int(c)] += 1
    if row:
        survivor_rows.append((A, sorted(row.items())))
print("weight classes by # distinct entries:", sorted(Counter(len(set(A)) for A in weights).items()))
print("total rank histogram:", sorted(hist.items()))
print("low-rank first-pass classification:", sorted(low.items()))
print("remaining rank histogram:", sorted(surviving.items()))
print("remaining by weight:", survivor_rows)
```
