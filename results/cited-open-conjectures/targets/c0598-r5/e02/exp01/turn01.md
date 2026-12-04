```python
from itertools import combinations, permutations
from collections import Counter

# Test whether attaching a fresh witness can ever introduce a P6.
# The four new vertices form a C4, are anticomplete to the two guards,
# and are complete to every other old vertex. In a hypothetical P6,
# its new vertices must therefore be a module.
P = set(range(6))
pn = [{j for j in P if abs(i-j) == 1} for i in P]
profiles = Counter()
for k in range(1, 5):
    for sub in combinations(range(6), k):
        S = set(sub)
        if any(0 < len(pn[i] & S) < k for i in P-S):
            continue
        if sum(not (pn[i] & S) for i in P-S) > 2:
            continue
        profiles[k] += 1
print("possible P6 profiles using 1,2,3,4 fresh vertices:",
      [profiles[k] for k in range(1, 5)])

# Bounded search, starting at four vertices per clique. For a guard x
# outside T, at least three vertices of T must avoid x: if only two
# avoided x, every vertex y of a third clique would have to miss both
# (guards x,y), leaving no matching to that clique for guards x,z in
# the fourth clique. Consequently all 4-by-4 cross graphs are matchings.
V = range(4)
M = [tuple(zip(I, J))
     for k in (2, 3, 4) for I in combinations(V, k)
     for J in permutations(V, k)]
assert len(M) == 192

def triple(ab, ac, bc):
    adj = [15 << (i//4*4) ^ (1 << i) for i in range(12)]
    edges = []
    for lo, hi, mat in ((0,4,ab), (0,8,ac), (4,8,bc)):
        es = [(lo+i, hi+j) for i,j in mat]
        for x,y in es:
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        edges.append(es)
    return adj, edges

def has_p6(adj):
    def extend(x, left, n):
        if n == 1:
            return True
        options = adj[x] & left
        rest = left & ~adj[x]
        while options:
            bit = options & -options
            options ^= bit
            if extend(bit.bit_length()-1, rest, n-1):
                return True
        return False
    return any(extend(x, ((1 << len(adj))-1) ^ (1 << x), 6)
               for x in range(len(adj)))

def single_guard_ok(adj, edges):
    # The unrepresented fourth clique will supply the second guard.
    for block, matching in enumerate(reversed(edges)):
        for x in range(4*block, 4*block+4):
            if sum(not (adj[x] & ((1 << u) | (1 << v)))
                   for u,v in matching) < 2:
                return False
    return True

counts = Counter()
survivors = Counter()
# Normalize AB to a diagonal prefix. Permutations preserving AB can
# put the domain of AC in prefix order separately inside/outside that
# prefix, and a permutation of C then orders the image. BC is arbitrary.
for m in (2,3,4):
    ab = tuple((i,i) for i in range(m))
    for s in range(m+1):
        for t in range(4-m+1):
            if s+t < 2:
                continue
            ac = tuple(zip((*range(s), *range(m,m+t)), range(s+t)))
            for bc in M:
                adj, edges = triple(ab, ac, bc)
                counts["normalized"] += 1
                w = single_guard_ok(adj, edges)
                p = has_p6(adj)
                counts["single-guard OK"] += w
                counts["P6-free"] += not p
                if w and not p:
                    counts["both"] += 1
                    survivors[m,len(ac),len(bc)] += 1
print("three-clique projections of the 4+4+4+4 search:", dict(counts))
print("survivors by AB,AC,BC matching sizes:", sorted(survivors.items()))
```
