```python
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement, product
from operator import xor

points = range(1, 8)
subs = [tuple(x for x in points if m >> (x-1) & 1) for m in range(128)]
subs = [s for s in subs if reduce(xor, s, 0) == 0]

def poly(tags, n, deleted=None):
    return Counter((len(s), sum(tags[x-1] for x in s) % n)
                   for s in subs if deleted not in s)

def layer(polys, n, target):
    dp = {(0, 0): 1}
    for p in polys:
        out = Counter()
        for (u,z), v in dp.items():
            for (d,r), w in p.items():
                if u+d <= target:
                    out[u+d, (z+r) % n] += v*w
        dp = out
    return tuple(dp.get((target,r), 0) for r in range(n))

# For n=2q, three batches of q full blocks suffice if three arbitrary
# representative blocks have a length-18 zero sum modulo 2.
types = Counter()
for tags in product(range(2), repeat=7):
    types[tuple(sorted(poly(tags, 2).items()))] += 1
hist = Counter()
for a,b,c in combinations_with_replacement(types, 3):
    polys = [dict(t) for t in (a,b,c)]
    count = layer(polys, 2, 18)[0]
    # Weight by all ordered choices of three actual tag vectors.
    permutations = {1:1, 2:3, 3:6}[len(set((a,b,c)))]
    hist[count] += permutations*types[a]*types[b]*types[c]
assert sum(hist.values()) == 128**3
print("distinct parity block polynomials:", len(types))
print("N18: number of ordered binary tag triples:", sorted(hist.items()))
print("minimum synchronized witnesses for any n=2q:", min(hist))

# Check the n=4 extremum with all three templates distinct and present.
# Template B adds twice the low binary coordinate, invisible on xor-zero sets.
A = (0,)*7
B = tuple(2*(x & 1) for x in points)
C = (0,0,1,0,1,1,1)
pA, pB, h = poly(A,4), poly(B,4), poly(C,4,deleted=7)
assert pA == pB
v = layer([pA]*4+[pB]*5+[h], 4, 36)
print("distinct templates and positive multiplicities:", (A,B,C), (4,5,1))
print("full A/B and punctured C polynomials:", sorted(pA.items()), sorted(h.items()))
print("exact length-36 coefficients:", v)
assert v[0] == 3618692875
```
