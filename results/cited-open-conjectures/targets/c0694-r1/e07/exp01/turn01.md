```python
from itertools import permutations, combinations
from collections import Counter
from math import comb

N = 16
I = tuple(range(N))
def perm(*cycles):
    p = list(I)
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i] = j
    return tuple(p)

def dist(p, q):
    return sum(a != b for a, b in zip(p, q))

def cycles(U):
    return [(U[0],) + s for s in permutations(U[1:])]

V = tuple(range(5))
C = cycles(V)
P = [perm(c) for c in C]
cliques = []
def visit(chosen, remaining):
    cliques.append(chosen)
    for j, a in enumerate(remaining):
        visit(chosen + (a,), [b for b in remaining[j+1:] if dist(P[a], P[b]) == 5])
visit((), list(range(24)))
print("labeled compatible five-set selections by size:", sorted(Counter(map(len, cliques)).items()))
for S in cliques:
    for x in V:
        projected = [perm(tuple(v for v in C[i] if v != x)) for i in S]
        assert len(set(projected)) == len(S)

def orbit_reps(k, pin_cycles):
    s = sum(map(len, pin_cycles))
    rotations = [list(range(s))]
    for c in pin_cycles:
        rotations = [[(c[(c.index(v)+r) % len(c)] if v in c else v) for v in g]
                     for g in rotations for r in range(len(c))]
    ans = []
    for j in range(min(k,s)+1):
        for B in combinations(range(s), j):
            orb = {tuple(sorted(g[v] for v in B)) for g in rotations}
            if B == min(orb):
                ans.append((B + tuple(range(s,s+k-j)), len(orb)*comb(N-s,k-j)))
    assert sum(m for _,m in ans) == comb(N,k)
    return ans

for pcs in [((0,1,2,3,4),), ((0,1,2,3),(4,5))]:
    pin = perm(*pcs)
    H4, H5 = (orbit_reps(k,pcs) for k in (4,5))
    spectrum, totals = Counter(), Counter()
    for U,m in H5:
        pp = [perm(c) for c in cycles(U)]
        allowed = {i for i,p in enumerate(pp) if p == pin or dist(p,pin) >= 5}
        must = {i for i,p in enumerate(pp) if p == pin}
        sizes = Counter(len(S) for S in cliques if must.issubset(S) and allowed.issuperset(S))
        spectrum[tuple(sizes[k] for k in range(5))] += m
        for k,v in sizes.items():
            totals[k] += v*m
    print("pin", pcs, "four/five-set orbit counts",len(H4),len(H5))
    print("selection-size histograms -> number of five-sets:", sorted(spectrum.items()))
    print("labeled (U,selection) totals:", sorted(totals.items()))
print("target from supplied five-cycle marginal:",
      comb(N,4)*6, "rows;", 910*5, "five-cycle hits;", comb(N,4)*6 - 910*5, "remaining rows")
```
