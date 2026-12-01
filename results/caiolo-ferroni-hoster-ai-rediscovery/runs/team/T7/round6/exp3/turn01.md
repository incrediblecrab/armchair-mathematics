```python
from itertools import combinations
from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from scipy.optimize import linprog

edges = list(combinations(range(4), 2))
pc = int.bit_count

def submasks(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def graphic(m):
    p = list(range(4))
    for i, (a, b) in enumerate(edges):
        if m >> i & 1:
            u, v = p[a], p[b]
            p = [u if z == v else z for z in p]
    return (4 - len(set(p)),
            sum(1 << i for i, (a, b) in enumerate(edges) if p[a] == p[b]))

gr, gc = zip(*(graphic(m) for m in range(64)))
stable = [s for s in range(32) if not (s & (s << 1))]

def run(k):
    E = (1 << (6 + k)) - 1
    rank = [gr[m & 63] + pc(m >> 6) for m in range(E + 1)]
    cl = [gc[m & 63] | (m & ~63) for m in range(E + 1)]
    flats = [[m for m in range(E + 1) if cl[m] == m and rank[m] == j]
             for j in range(4 + k)]
    small = flats[6]
    large = sorted(h for level in flats[7:] for h in level if h != E)
    eligible = {h for h in range(E) if rank[h] >= 6 and
                all(not (cl[x] & ~h) for x in submasks(h) if rank[x] <= 5)}
    assert eligible == set(small + large)
    bases = [b for b in range(E + 1) if pc(b) == rank[b] == 6]
    assert {cl[b] for b in bases} == set(small)

    # Counts of flags with prescribed ranks 1..5, specified by their last flat.
    ends = [{0: 1}]
    for m in range(1, 32):
        j = m.bit_length()
        prev = ends[m ^ (1 << (j - 1))]
        ends.append({f: sum(v for a, v in prev.items() if not (a & ~f))
                     for f in flats[j]})

    # Each stable S omits rank 6. In flag-h inversion, the contributions
    # without rank 6 are therefore the negatives of the same weights with it.
    @cache
    def V(h):
        f = [sum(v for a, v in row.items() if not (a & ~h)) for row in ends]
        g = [0] * 4
        for s in stable:
            a = 31 ^ s
            g[pc(s)] += sum((-1)**pc(a ^ m) * f[m] for m in submasks(a))
        return tuple(g)

    base = tuple(sum(V(f)[i] for f in small) - V(E)[i] for i in range(4))
    delta = {h: tuple(V(h)[i] - sum(V(f)[i] for f in small if not (f & ~h))
                      for i in range(4)) for h in large}

    # The graph-flat orbit is determined by its edge count (0,1,2,3,6).
    def orbits(items):
        d = defaultdict(list)
        for h in items:
            d[pc(h & 63), pc(h >> 6)].append(h)
        return dict(sorted(d.items()))

    rows, cols = orbits(small), orbits(large)
    A = []
    for fs in rows.values():
        signatures = {tuple(sum(not (f & ~h) for h in hs) for hs in cols.values())
                      for f in fs}
        assert len(signatures) == 1
        A.append(signatures.pop())
    D = []
    for hs in cols.values():
        assert len({delta[h] for h in hs}) == 1
        D.append(delta[hs[0]])

    print(f"\nk={k}: bases={len(bases)}, rank-6 flats={len(small)}, larger={len(large)}")
    print("base G (ascending):", base)
    print("large orbit (edge count,coloop count), multiplicity, replacement delta:")
    for (typ, hs), d in zip(cols.items(), D):
        print(typ, len(hs), d)
    print("constraint orbit, multiplicity, incidence row:")
    for (typ, fs), row in zip(rows.items(), A):
        print(typ, len(fs), row)

    def dot(u, v):
        return sum(a*b for a, b in zip(u, v))

    for name, coeff, sense in [
        ("13^3 G(-1/13)", (2197, -169, 13, -1), 1),
        ("2^3 G(-1/2)", (8, -4, 2, -1), -1),
        ("G(0)", (1, 0, 0, 0), -1),
        ("[t^3]G", (0, 0, 0, 1), -1),
    ]:
        profit = [sense * len(hs) * dot(coeff, d) for hs, d in zip(cols.values(), D)]
        res = linprog([-v for v in profit], A_ub=A, b_ub=[1]*len(A),
                      bounds=(0, None), method="highs")
        assert res.success, res.message
        rat = lambda a: Q(float(a)).limit_denominator(100000)
        x = tuple(map(rat, res.x))
        y = tuple(rat(-a) for a in res.ineqlin.marginals)
        assert min(x) >= 0 and all(dot(row, x) <= 1 for row in A)
        assert min(y) >= 0 and all(dot(col, y) >= v for col, v in zip(zip(*A), profit))
        assert dot(profit, x) == sum(y)
        opt = dot(coeff, base) + sense * sum(y)
        print("LP", "max" if sense == 1 else "min", name, "=", opt,
              "; primal", tuple(map(str, x)), "; dual", tuple(map(str, y)))

for k in (5, 6):
    run(k)
```
