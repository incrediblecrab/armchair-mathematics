```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt
from pysat.solvers import Minisat22

def rot(p):
    return p[1], p[2], p[0]

def rep(p):
    return min(p, rot(p), rot(rot(p)))

def primitive(v):
    g = gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)

def search(r):
    h = isqrt(r)
    P = [p for p in product(range(-h, h+1), repeat=3)
         if sum(x*x for x in p) == r]
    reps = sorted({rep(p) for p in P})
    n = len(reps)
    assert len(P) == 3*n
    index = {p: i+1 for i, p in enumerate(reps)}
    orbit = {p: index[rep(p)] for p in P}

    chords = defaultdict(list)
    for p, q in combinations(P, 2):
        d = primitive(tuple(b-a for a, b in zip(p, q)))
        chords[d].append(tuple(sorted((orbit[p], orbit[q]))))
    polys = set()
    for pairs in chords.values():
        poly = tuple(sorted(t for t, k in Counter(pairs).items() if k % 2))
        if poly:
            polys.add(poly)

    clauses, products = [], {}
    top = n
    def fresh():
        nonlocal top
        top += 1
        return top

    def term(i, j):
        if i == j:
            return i
        if (i, j) not in products:
            z = products[i, j] = fresh()
            clauses.extend([[-z, i], [-z, j], [z, -i, -j]])
        return products[i, j]

    def even(xs):
        a, *rest = xs
        for b in rest:
            z = fresh()
            clauses.extend([[a, b, -z], [-a, -b, -z],
                            [a, -b, z], [-a, b, z]])
            a = z
        clauses.append([-a])

    for poly in sorted(polys, key=lambda p: (len(p), p)):
        even([term(i, j) for i, j in poly])
    even(list(range(1, n+1)))  # each orbit has odd size
    clauses.append(list(range(1, n+1)))  # exclude only the empty mask

    print("r", r, "points", len(P), "orbits", n, "chord directions", len(chords),
          "distinct nonzero equations by term count",
          sorted(Counter(map(len, polys)).items()), flush=True)
    stats = Counter()
    with Minisat22(bootstrap_with=clauses) as solver:
        while solver.solve():
            model = set(solver.get_model())
            on = {i for i in range(1, n+1) if i in model}
            S = {p for p in P if orbit[p] in on}
            # Each selected orbit is a noncollinear triangle in x+y+z=constant.
            dim = 2 if len({sum(p) for p in S}) == 1 else 3
            antipodal = all(tuple(-x for x in p) in S for p in S)
            stats[len(S), dim, antipodal] += 1

            # Recount the actual selected chords, without orbit polynomials.
            check = Counter(primitive(tuple(b-a for a, b in zip(p, q)))
                            for p, q in combinations(sorted(S), 2))
            assert len(S) % 2 == 0 and all(k % 2 == 0 for k in check.values())
            if dim == 3 and not antipodal:
                print("LINE SURVIVOR", r, [reps[i-1] for i in sorted(on)], flush=True)
            solver.add_clause([-i if i in on else i for i in range(1, n+1)])
    print("EXHAUSTED", r, "nonempty line-even masks", sum(stats.values()),
          "by (size, dimension, antipodal)", sorted(stats.items()), flush=True)

for r in (41, 50, 65):
    search(r)
```
