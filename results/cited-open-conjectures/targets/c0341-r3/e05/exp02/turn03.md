```python
from itertools import combinations

colors = tuple(sum(1 << i for i in t) for t in combinations(range(7), 3))
by_overlap = [
    {a: {b for b in colors if (a & b).bit_count() == r} for a in colors}
    for r in range(4)
]
disjoint = by_overlap[0]
walk = [{a: {a} for a in colors}]
for length in range(1, 10):
    walk.append({a: set().union(*(disjoint[b] for b in walk[-1][a])) for a in colors})
print("reachable ordered boundary pairs by ordinary path length 0..9:",
      [sum(map(len, R.values())) for R in walk])
assert all(len(walk[7][a]) == 35 for a in colors)

# A deleted edge on the initial C9 or the newly added 7-path (with y=z
# in color) is a marked step of a closed walk. Test every root color and
# mark position, retaining all exactly achievable integer overlaps.
for L in (7, 9):
    attainable = set()
    for a in colors:
        for i in range(L):
            overlaps = tuple(r for r in range(4) if any(
                by_overlap[r][b] & walk[L-1-i][a] for b in walk[i][a]))
            attainable.add(overlaps)
    print("closed length", L, "all (root color, marked step) overlap spectra:", attainable)
    assert attainable == {(0,1,2,3)}

# Invariant: any specified degree-two vertex can have differently colored
# neighbors. Old colorings extend by copying y to z; a new path can use C7.
C7 = [sum(1 << ((i+2*j)%7) for j in range(3)) for i in range(7)]
C9 = C7 + C7[:2]
for C in (C7, C9):
    L = len(C)
    assert all(C[(i+1)%L] in disjoint[C[i]] for i in range(L))
    split = [i for i in range(L) if C[i-1] != C[(i+1)%L]]
    assert len(split)==7 if L==7 else len(split)>0
    print("cycle masks", C, "centers with different neighbors", split)

# Delete connector z-u. Start with an old coloring splitting u,v at y.
# Check every possible triple of boundary colors, including orientation.
triples = 0
for y in colors:
    for u in disjoint[y]:
        for v in disjoint[y] - {u}:
            possible = tuple(r for r in range(4)
                             if disjoint[v] & by_overlap[r][u] & walk[7][y])
            assert possible == (0,1)
            triples += 1
print("connector extension: all", triples, "ordered split triples realize exactly {0,1}")
```
