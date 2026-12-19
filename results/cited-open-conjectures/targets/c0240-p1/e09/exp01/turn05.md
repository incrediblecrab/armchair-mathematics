```python
from collections import Counter
from itertools import combinations, product

# Close the single unresolved auxiliary core, using actual hole unions.
n = 5
G = (1 << n) - 1
D = (1 << 4) - 1
blocks = [((D << t) & G) | (D >> (n - t)) for t in range(n)]
P = [sum(1 << t for t, b in enumerate(blocks) if not (h & ~b))
     for h in range(G + 1)]
assert all(bool(P[x] & P[y]) == any(not ((x | y) & ~b) for b in blocks)
           for x, y in product(range(G + 1), repeat=2))
pairs = [(x, G ^ x) for x in range(G + 1) if x < (G ^ x)]
star = [x for x in range(G + 1) if x & ~D == 0]
assert len({x for pair in pairs for x in pair}) == G + 1
assert all(not (P[x] & P[y]) for x, y in pairs)
assert all(P[x] & P[y] for x, y in product(star, repeat=2))
print("Last core Z/5, D={0,1,2,3}: incompatible complementary pairs,",
      "verified ordered star pairs, exact maximum:", len(pairs), len(star)**2, len(star))
assert len(pairs) == len(star) == 16

# Audit termination of the order-two descent, including mergers of
# fibers with no point collision. Q contains projected occupied points;
# R contains projected points with both lifts present.
def branches(s):
    if not s:
        yield (), ()
        return
    a, rest = s[0], s[1:]
    for q, r in branches(rest):
        yield (a,) + q, r
    for j, b in enumerate(rest):
        for q, r in branches(rest[:j] + rest[j+1:]):
            for overlap in range(max(0, a+b-3), min(a,b)+1):
                yield (a+b-overlap,) + q, ((overlap,) + r if overlap else r)

hard = (3,3,2,1,1)
aux = {(2,1), (3,2,1), (3,2,1,1), (3,3,2,1)}
for s in [hard] + sorted(aux):
    children = set()
    for q, r in branches(s):
        assert sum(q) + sum(r) == sum(s)
        children.update(tuple(sorted(x, reverse=True)) for x in (q,r))
    mixed = {x for x in children if 1 in x and 2 in x}
    pure = children - mixed
    assert s in mixed and mixed - {s} <= aux
    assert all(sum(x) < sum(s) for x in mixed - {s})
    assert all(len(x) <= 4 for x in pure)
    print("C2 descent", s, "smaller mixed children:", sorted(mixed - {s}),
          "maximum pure width:", max(map(len, pure)))

# Independent integer-minor cutoff for ordinary cores and auxiliary
# mixed cores, all of which use at most four representatives.
for m in range(1,5):
    f = m-1
    E = [tuple(int(i == j) for j in range(1,m)) for i in range(m)]
    labels = {tuple(a-b-c for a,b,c in zip(x,y,z)) for x,y,z in product(E, repeat=3)}
    rows = {min(tuple(a-b for a,b in zip(x,y)), tuple(b-a for a,b in zip(x,y)))
            for x,y in combinations(labels,2)}
    maxima = []
    if f >= 1:
        maxima.append(max(abs(v) for row in rows for v in row))
    if f >= 2:
        maxima.append(max(abs(x[i]*y[j]-x[j]*y[i]) for x,y in combinations(rows,2)
                          for i,j in combinations(range(f),2)))
    if f == 3:
        maxima.append(max(abs(x[0]*(y[1]*z[2]-y[2]*z[1])
                              -x[1]*(y[0]*z[2]-y[2]*z[0])
                              +x[2]*(y[0]*z[1]-y[1]*z[0]))
                          for x,y,z in combinations(rows,3)))
    assert all(v <= 3**r for r,v in enumerate(maxima,1))
    print("representatives:", m, "shift labels / relation rows:", len(labels), len(rows),
          "maximum absolute minors by positive rank:", maxima)
```
