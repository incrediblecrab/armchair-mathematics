```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
import numpy as np

# Determine the exact minimum on the 128 same-sign, connectivity-two
# graphs from turn 2. Four-colour witnesses are already verified for all
# of them. Count labelled three-colourings, without imposing a planting.
K = range(3)
lines = ((0,1,2), (0,3,4), (0,5,6), (1,3,5),
         (1,4,6), (2,3,6), (2,4,5))
incident = [tuple(i for i,L in enumerate(lines) if p in L) for p in range(7)]
F = Counter()
for points in product(K, repeat=7):
    for a in K:
        # H minus (point 0, line 0): a is the exterior colour at line 0.
        seen = [{a, points[1], points[2]}]
        seen.extend({points[p] for p in L} for L in lines[1:])
        if any(len(s) != 2 for s in seen):
            continue
        lc = [3 - sum(s) for s in seen]  # unique proper third colour
        for b in K:  # exterior colour at point 0
            for p in range(7):
                s = {b if (p,i) == (0,0) else lc[i] for i in incident[p]}
                if points[p] in s or len(s) != 2:
                    break
            else:
                F[a,b,lc[0],points[0]] += 1

print("H minus one edge: (exterior left/right, observed left/right, multiplicity),"
      " normalized to first exterior colour 0:")
print(sorted((*t,n) for t,n in F.items() if t[0] == 0))
print("Labelled fall 3-colourings of intact H:", sum(F[a,b,b,a] for a,b in product(K, repeat=2)))

V = range(4)
edges = [(i,j) for i in V for j in V if i != j]  # core left i, right 4+j
idx = {e:k for k,e in enumerate(edges)}
nb = [tuple(j for j in V if j != i) for i in V]
states = [(a,obs) for a in K for obs in product(K,repeat=3)
          if a not in obs and len(set(obs)) == 2]
assert len(states) == 18

# A core vertex state specifies its colour and all three observed colours.
# A marked edge contributes the number of realisations of its punctured H;
# an unmarked edge simply identifies each observation with the opposite colour.
W = {}
for i,j in edges:
    for marked in (0,1):
        W[i,j,marked] = np.array([
            [F[a,b,h[nb[i].index(j)],k[nb[j].index(i)]] if marked
             else int(h[nb[i].index(j)] == b and k[nb[j].index(i)] == a)
             for b,k in states] for a,h in states], dtype=np.int64)

assert 18 * max(F.values())**3 < 2**63
@cache
def right_factor(j, flags):
    A,B,C = (W[i,j,m] for i,m in zip(nb[j],flags))
    # Sum out this right vertex's state. Remaining axes are its three
    # left neighbours in increasing order; insert its missing fourth axis.
    T = np.einsum("ad,bd,cd->abc", A,B,C)
    return np.expand_dims(T.astype(object), j)

def count_three(mask):
    t = 1
    for j in V:
        t = t * right_factor(j, tuple((mask >> idx[i,j]) & 1 for i in nb[j]))
    return int(t.sum())  # Python integers throughout the global contraction

# Independent direct core-colour enumeration for zero and one decoration.
def direct_one(decorate):
    ans = 0
    for c in product(K, repeat=8):
        if any(c[i] == c[4+j] for i,j in edges if not decorate or (i,j) != edges[0]):
            continue
        for h,k in product(K, repeat=2):
            l,r = edges[0]
            if decorate:
                w = F[c[l],c[4+r],h,k]
            else:
                w = int((h,k) == (c[4+r],c[l]))
            if not w:
                continue
            seen = [set() for _ in c]
            for i,j in edges:
                seen[i].add(h if (i,j) == edges[0] else c[4+j])
                seen[4+j].add(k if (i,j) == edges[0] else c[i])
            if all(len(s) == 2 and a not in s for a,s in zip(c,seen)):
                ans += w
    return ans

for m in (0,1):
    assert count_three(m) == direct_one(m)

terms = []
for p in permutations(V):
    if all(i != p[i] for i in V):
        M = sum(1 << idx[i,p[i]] for i in V)
        sign = sum(p[i] > p[j] for i in V for j in V if i < j) % 2
        terms.append((M,sign))
same = [mask for mask in range(4096)
        if len({(s + (M & mask).bit_count()) % 2 for M,s in terms}) == 1]
assert len(same) == 128

# Reduce only by explicit automorphisms: simultaneous permutation of
# the cube indices and swapping the sides (point-line duality in H).
assert all(F[a,b,h,k] == F[b,a,k,h] for a,b,h,k in product(K,repeat=4))
actions = [[idx[(p[j],p[i]) if flip else (p[i],p[j])] for i,j in edges]
           for p in permutations(V) for flip in (False,True)]
def representative(mask):
    return min(sum(1 << move[i] for i in range(12) if mask >> i & 1)
               for move in actions)

orbits = Counter(representative(m) for m in same)
hist = defaultdict(Counter)
print("Orbit representative (12-bit mask in lexicographic edge order),"
      " orbit size, graph order, exact labelled fall 3-colourings:")
for m,n in sorted(orbits.items(), key=lambda it:(it[0].bit_count(),it[0])):
    t = count_three(m)
    hist[m.bit_count()][3 if t else 4] += n
    print(f"{m:03x}", n, 8 + 14*m.bit_count(), t)
print("Exact minimum distribution by number of marked edges:",
      [(s,dict(sorted(v.items()))) for s,v in sorted(hist.items())])
```
