```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independent labelled enumeration, without the graph atlas or isomorphism tests.
W = [w for w in range(256) if w.bit_count() == 4]
wid = {w: i + 1 for i, w in enumerate(W)}
inc = [sum(1 << i for i, w in enumerate(W) if w & (1 << v)) for v in range(8)]
opts = [sum(1 << i for i, w in enumerate(W) if not w & u) for u in range(256)]
guard = {u: 71 + u for u in range(256) if u.bit_count() <= 4}
pool = IDPool(start_from=327)
solver = Solver(name="g3")
for u, g in guard.items():
    solver.add_clause([-g] + [wid[w] for w in W if not w & u])
for v in range(8):
    lits = [wid[w] for w in W if w & (1 << v)]
    solver.append_formula(CardEnc.atmost(lits, 4, vpool=pool).clauses)

def rejection(holes):
    unions = {a | b for a, b in combinations_with_replacement(holes, 2)}
    assert len(holes) == len(set(holes)) == 17 and all(u in guard for u in unions)
    forced = sum(opts[u] for u in unions if u.bit_count() == 4)
    if forced.bit_count() > 8:
        return "over 8 forced"
    deg = [(forced & iv).bit_count() for iv in inc]
    if max(deg) > 4:
        return "forced degree over 4"
    allowed = (1 << 70) - 1
    for d, iv in zip(deg, inc):
        if d == 4:
            allowed &= ~iv
    if any(not opts[u] & (allowed | forced) for u in unions):
        return "uncovered after saturation"
    if not solver.solve(assumptions=[guard[u] for u in unions]):
        return "capacity SAT unsatisfiable"
    model = set(solver.get_model())
    print("SURVIVOR", sorted(holes), [w for w in W if wid[w] in model], flush=True)
    return "survives"

grand = Counter()
for k in range(5, 9):
    points = [1 << i for i in range(k)]
    edges = [a | b for a, b in combinations(points, 2)]
    base = [0] + points
    counts = Counter()

    # With no triples there must be 16-k >= 8 edges. A pairwise-intersecting
    # simple graph is a star or triangle and has at most 7 edges.
    # Normalize one unordered disjoint edge pair to {0,1}, {2,3}.
    for rest in combinations([e for e in edges if e not in (3, 12)], 14-k):
        es = (3, 12) + rest
        mult = sum(not (a & b) for a, b in combinations(es, 2))
        counts["matching", mult, rejection(base + list(es))] += 1

    # Otherwise normalize one triple to {0,1,2}. Every edge intersects it
    # and every other triple shares at least two of its labels.
    fixed = (3, 5, 6)
    extra = [e for e in edges if e & 7 and e not in fixed]
    other = [a | b | c for a, b, c in combinations(points, 3)
             if (a | b | c) != 7 and ((a | b | c) & 7).bit_count() >= 2]
    for j in range(min(len(extra), 12-k) + 1):
        for rest in combinations(extra, j):
            es = fixed + rest
            nt = 16-k-len(es)
            ts = [t for t in other
                  if all(e in es for e in edges if e & t == e)
                  and all(t & e for e in es)]
            for more in combinations(ts, nt-1):
                if any((a | b).bit_count() > 4 for a, b in combinations(more, 2)):
                    continue
                counts["triple", nt, rejection(base + list(es) + [7] + list(more))] += 1

    # Undo the normalization by double counting marked families. Also choose
    # which k of the eight labels occur as singleton holes.
    labelled = Counter()
    for (mode, marks, result), count in counts.items():
        anchors = 3*comb(k, 4) if mode == "matching" else comb(k, 3)
        assert count*anchors % marks == 0
        labelled[result] += count*anchors//marks * comb(8, k)
    print("k", k, "normalized", sum(counts.values()), "labelled", dict(labelled), flush=True)
    grand.update(labelled)
solver.delete()
print("All labelled 17-word candidates:", sum(grand.values()), dict(grand))
```
