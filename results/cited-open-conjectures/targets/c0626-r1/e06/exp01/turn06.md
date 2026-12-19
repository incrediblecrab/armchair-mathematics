```python
from collections import Counter
from itertools import combinations
from functools import reduce
from math import comb, factorial, prod
from operator import xor

# Coordinates: (three-bit binary label, x mod 9, y mod 9).
def indexed_counts(S, targets):
    limit = max(targets)
    d = {(0, 0, 0, 0): 1}
    for (b, x, y), m in Counter(S).items():
        nxt = Counter()
        for (k, r, u, v), count in d.items():
            for j in range(min(m, limit-k)+1):
                key = (k+j, r ^ (b if j % 2 else 0), (u+j*x)%9, (v+j*y)%9)
                nxt[key] += count * comb(m, j)
        d = nxt
    return {k: d.get((k, 0, 0, 0), 0) for k in targets}

# Separate the 24-block coefficient equations alone from the augmented
# modulo-3 packing test that excluded every residual in the census.
h = (5, 5, 5, 4, 4, 0, 0)
pair_sites = (0, 1, 2, 3, 6, 0, 0)  # residue index x+3y
point = [(i+1, 2*(s%3)%3, 2*(s//3)%3) for i,s in enumerate(pair_sites)]
R = [g for g,m in zip(point,h) for _ in range(2*m+1)]
assert len(R) == 53 and reduce(xor,(b for b,x,y in R)) == 0
quad = [q for q in combinations(range(7),4)
        if reduce(xor,(point[i][0] for i in q)) == 0]
assert len(quad) == 7

# A 24-block packing covers 48, 50 or 52 terms. 48 requires 24 equal-label
# pairs, but only 23 exist. 52 omits a binary-zero term, but none exists.
# Thus every packing consists of 23 pairs and one of these seven quadruples.
def identity_coefficient(blocks):
    d = {(0,0,0): 1}
    for a,b,c in blocks:
        e = Counter(d)
        for (x,y,z), n in d.items():
            e[(x+a)%9,(y+b)%9,(z+c)%9] -= n
        d = e
    return d.get((0,0,0),0)

pairs = [(2*x,2*y,1) for (_,x,y),m in zip(point,h) for _ in range(m)]
coeff = [identity_coefficient(pairs+[(sum(point[i][1] for i in q),
                                      sum(point[i][2] for i in q),2)])
         for q in quad]
assert all(c%3 == 1 for c in coeff)
packings = len(quad)*prod(factorial(2*m+1)//(2**m*factorial(m)) for m in h)
print("Explicit residual passing all coefficient equations:", sorted(Counter(R).items()))
print("Number of indexed unordered 24-block packings:", packings)
print("Seven exact signed identity coefficients:", coeff)
print("Actual indexed zero counts of this residual:", indexed_counts(R,(18,36)))

# Sharpness and the strict failure at k=1, independently from the census.
zero = (0,0,0)
T = [(1,0,0)] + [(2,1,0)]*17 + [(4,0,1)]*17
U = T + [(7,1,1)]  # append -sum(T)
for name,S,targets in [
    ("zero-sum-free basis sequence",T,tuple(range(1,36))),
    ("k=1 strict lower witness",[zero]*17+U,(18,36)),
    ("one below k=2 threshold",[zero]*35+T,(36,)),
    ("at k=2 threshold",[zero]*36+T,(36,)),
]:
    n = indexed_counts(S,targets)
    print(name, "length",len(S), "counts",n if len(n)<4 else sum(n.values()))
```
