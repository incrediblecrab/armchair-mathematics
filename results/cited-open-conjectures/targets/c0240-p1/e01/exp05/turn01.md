```python
from collections import Counter
from itertools import combinations, product
from functools import reduce
from operator import or_
import networkx as nx
from sympy import primerange

def mask(xs):
    return sum(1 << x for x in xs)

def submasks(m):
    yield m
    while m:
        m = (m - 1) & m
        yield m

def rows(m):
    return tuple(i for i in range(m.bit_length()) if (m >> i) & 1)

def row_bounds(q, b, hs, best):
    # For h=1 the puncture removes its whole row. For h>1 this
    # row graph is a relaxation; actual point unions are checked below.
    base = (1, 2, b) if hs == (1,) else (0, 1, 2, b)
    blocks = [mask((i+a) % q for a in base) for i in range(q)]
    allowed = {u for block in blocks for u in submasks(block)}
    for s in range(1, len(base)+1):
        anchors = {mask((x-t[0]) % q for x in t)
                   for t in combinations(base, s)}
        for anchor in sorted(anchors):
            containing = [w for w in blocks if anchor & ~w == 0]
            assert containing
            if reduce(or_, containing).bit_count() <= 4:
                continue
            # Anchor a member of largest row support. Every other
            # support lies in a block containing that entire anchor.
            vertices = sorted({u for w in containing for u in submasks(w)
                               if 0 < u.bit_count() <= s})
            graph = nx.Graph()
            graph.add_nodes_from(vertices)
            graph.add_edges_from((u,v) for u,v in combinations(vertices, 2)
                                 if (u | v) in allowed)
            for clique in nx.find_cliques(graph):
                assert anchor in clique
                if reduce(or_, clique).bit_count() <= 4:
                    continue
                for h in hs:
                    count = 1 + sum(((1 << h)-1)**u.bit_count() for u in clique)
                    if count > best[h][0]:
                        best[h] = (count, q, b, sorted(clique))

def point_check(q, b, h, supports=None):
    n = q*h
    A = {0, 1, 2, b}
    D = mask(x for x in range(n) if x % q in A and x != 0)
    full = (1 << n)-1
    B = full ^ D
    translates = [((B << t) | (B >> (n-t))) & full for t in range(n)]
    # For each possible hole union, record an actual translation t,
    # not just its row: t is uncovered and B+t avoids the entire union.
    witness = {}
    for t, Bt in enumerate(translates):
        for u in submasks(full ^ Bt):
            witness.setdefault(u, t)
    if supports is None:
        holes = list(submasks(D))
    else:
        holes = [0]
        for u in supports:
            fibres = [mask(r+k*q for k in range(h)) for r in rows(u)]
            holes.extend(map(sum, product(*(tuple(submasks(f))[:-1] for f in fibres))))
    assert len(holes) == len(set(holes))
    missing = 255
    assert n < missing
    record = bytearray()
    for j, x in enumerate(holes):
        for y in holes[:j+1]:
            union = x | y
            t = witness.get(union, missing)
            if t != missing:
                assert not (union & (1 << t)) and not (union & translates[t])
            record.append(t)
    hist = Counter(record)
    failures = hist.pop(missing, 0)
    return len(holes), len(record), failures, dict(sorted(hist.items()))

best = {h: (0, None, None, None) for h in (1,2,3)}
tested = 0
for q in primerange(7, 44):
    for b in range(3, q):
        tested += 1
        row_bounds(q, b, (1,), best)
        row_bounds(q, b, (2,3), best)

print("Number of (q,b) tested per fibre size:", tested)
for h, (upper, q, b, clique) in best.items():
    target = 1 << (4*h-1)
    # If all holes together occupy at most four rows, pair subsets
    # with their complements inside four rows: the remaining (q-4)h
    # points are one short of |B|. Hence this case is bounded by target.
    print("h, benchmark, largest nonlocal row upper bound:", h, target, upper)
    print("  attaining row relaxation: q,b =", q,b, "supports =", list(map(rows,clique)))
    print("  point test (members, unordered pairs incl. self, failures, witness histogram):",
          point_check(q,b,h,clique))
    canonical = point_check(7,4,h)
    assert canonical[:3] == (target, target*(target+1)//2, 0)
    print("  fixed-translate family at (7,4):", canonical)
    print("  exact maximum for every tested (q,b):", target if upper <= target else "unresolved")
```
