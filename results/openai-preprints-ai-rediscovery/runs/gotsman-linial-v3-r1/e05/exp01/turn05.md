```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from math import gcd
from fractions import Fraction

# Enumerate real quadratics on five bits with at most 12 of 32 values nonzero.
# Split on the last bit, translating it so the lighter slice comes first.
# Quotient that slice by signed permutations of its four coordinates.
N = 16
G = []
for pi in permutations(range(4)):
    perm = [sum(((x >> i) & 1) << pi[i] for i in range(4)) for x in range(N)]
    for a in range(N):
        G.append([x ^ a for x in perm])

def mask(xs):
    return sum(1 << x for x in xs)

def primitive(b):
    h = reduce(gcd, b, 0)
    if next(x for x in b if x) < 0:
        h = -h
    return tuple(x // h for x in b)

def kill(K, j):
    """Integer basis over Q after imposing evaluation j = 0."""
    t = next((i for i, b in enumerate(K) if b[j]), None)
    if t is None:
        return K
    p = K[t]
    return tuple(b if not b[j] else primitive([p[j]*v - b[j]*w for v,w in zip(b,p)])
                 for i,b in enumerate(K) if i != t)

M = [s for s in range(32) if s.bit_count() <= 2]
V = tuple(tuple(int(x & s == s) for x in range(32)) for s in M)
# Zero lighter slice is excluded: the support lies in a coordinate flat.
# We also enumerate lighter sizes 1,2,3 rather than assume a minimum-distance lemma.
hist, unique_stats = Counter(), {}
seen0 = set()
for k in range(1,7):
    for points in combinations(range(N), k):
        a = mask(points)
        if a in seen0:
            continue
        seen0.update(mask(p[x] for x in points) for p in G)
        K0 = V
        for x in range(N):
            if not (a >> x) & 1:
                K0 = kill(K0, x)
        if any(not any(b[x] for b in K0) for x in points):
            continue

        # A lattice node is the entire subspace cut out by its common zeros.
        # Over R the generic support of a node is attained (finite hyperplane union).
        stack, visited = [K0], set()
        while stack:
            K = stack.pop()
            if not K or any(not any(b[x] for b in K) for x in points):
                continue
            right = tuple(x for x in range(N,32) if any(b[x] for b in K))
            key = mask(right)
            if key in visited:
                continue
            visited.add(key)
            if len(right) < k:
                continue
            S = points + right
            w = len(S)
            if w <= 12:
                # Reject containment in ANY proper F2-affine flat.
                if all(any(((x ^ S[0]) & t).bit_count() & 1 for x in S) for t in range(1,32)):
                    hist[w,len(K)] += 1
                    if len(K) == 1:
                        b, = K
                        ext = sum(b[x ^ (1<<i)] == 0 for x in S for i in range(5))
                        opp = sum(b[x] * b[x ^ (1<<i)] < 0 for x in S for i in range(5))
                        score = Fraction(ext + opp, w)
                        if w not in unique_stats or score > unique_stats[w][0]:
                            unique_stats[w] = (score, ext, opp, b)
            if len(K) > 1 and len(right) > k:
                stack.extend(kill(K, x) for x in right)

print("Support size and real nullity, counts after lighter-slice orbit reduction:", sorted(hist.items()))
for w,(score,ext,opp,b) in sorted(unique_stats.items()):
    print("weight", w, "best B/rho on nullity-one supports", score,
          "external, directed opposite", ext, opp, "evaluations", b)
```
