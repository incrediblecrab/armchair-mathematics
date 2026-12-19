```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import networkx as nx
import numpy as np
from pysat.solvers import Solver


def edge(a, b):
    return tuple(sorted((a, b)))


# Original octahedron: 0,1 are opposite, as are 2,3 and 4,5.
old_edges = [(a, b) for a, b in combinations(range(6), 2) if a // 2 != b // 2]
mid = {e: i + 6 for i, e in enumerate(old_edges)}
faces = []
for a, b, c in product((0, 1), (2, 3), (4, 5)):
    p, q, r = mid[a, b], mid[b, c], mid[a, c]
    faces.extend([(a, p, r), (b, p, q), (c, q, r), (p, q, r)])
faces = sorted(tuple(sorted(f)) for f in faces)
face_set = set(faces)
incident = defaultdict(list)
for i, f in enumerate(faces):
    for e in combinations(f, 2):
        incident[e].append(i)
assert len(faces) == 32 and len(incident) == 48
assert all(len(fs) == 2 for fs in incident.values())
sphere = nx.Graph(list(incident))
junction = mid[0, 2]

# All 12 midpoints are equivalent. Use every octahedral symmetry fixing this one.
sym = []
for perm in permutations(range(3)):
    for flip in product(range(2), repeat=3):
        g = [2 * perm[i // 2] + ((i % 2) ^ flip[i // 2]) for i in range(6)]
        g += [mid[edge(g[a], g[b])] for a, b in old_edges]
        if g[junction] == junction:
            sym.append(g)
assert len(sym) == 4


def orbit(arms):
    return {tuple(sorted(tuple(g[v] for v in arm) for arm in arms)) for g in sym}


cases = set()
starts = []
for A in combinations(sorted(sphere[junction]), 3):
    if any(tuple(sorted((junction, a, b))) in face_set for a, b in combinations(A, 2)):
        continue
    starts.append(A)
    options = []
    for a in A:
        cont = sorted(set(sphere[a]) - set(A) - {junction})
        options.append([(a,)] + [(a, b) for b in cont
                                  if tuple(sorted((junction, a, b))) not in face_set])
    for arms in product(*options):
        flat = sum(arms, ())
        if len(set(flat)) == len(flat):
            cases.add(tuple(sorted(arms)))
assert len(starts) == 2
reps = sorted({min(orbit(a)) for a in cases})
assert set().union(*(orbit(a) for a in reps)) == cases
assert sum(len(orbit(a)) for a in reps) == len(cases)


def open_disk(arms):
    slit = {edge(a, b) for arm in arms for a, b in zip((junction,) + arm, arm)}
    copy = {}
    n = 0
    for v in range(18):
        sectors = nx.Graph()
        sectors.add_nodes_from(i for i, f in enumerate(faces) if v in f)
        for e, fs in incident.items():
            if v in e and e not in slit:
                sectors.add_edge(*fs)
        for component in sorted(nx.connected_components(sectors), key=min):
            for i in component:
                copy[i, v] = n
            n += 1
    triangles = [tuple(copy[i, v] for v in f) for i, f in enumerate(faces)]
    for (a, b), fs in incident.items():
        copies = {edge(copy[i, a], copy[i, b]) for i in fs}
        if len(copies) != 1 + ((a, b) in slit):
            return "parallel edges", None, None
    multiplicity = Counter(edge(a, b) for f in triangles for a, b in combinations(f, 2))
    G = nx.Graph(list(multiplicity))
    boundary = nx.Graph([e for e, m in multiplicity.items() if m == 1])
    assert len(G) == n == 18 + len(slit) - 1
    assert len(G.edges) == 48 + len(slit)
    assert len(boundary.edges) == 2 * len(slit)
    assert set(multiplicity.values()) == {1, 2}
    assert nx.is_connected(G) and nx.is_connected(boundary)
    assert all(d == 2 for _, d in boundary.degree())
    assert n - len(G.edges) + len(triangles) == 1
    for v in G:
        link = nx.Graph([tuple(w for w in f if w != v) for f in triangles if v in f])
        degs = [d for _, d in link.degree()]
        assert nx.is_connected(link) and set(degs) <= {1, 2}
        assert degs.count(1) == (2 if v in boundary else 0)
    if min(dict(G.degree()).values()) < 3:
        return "degree below three", None, None
    return "disk", [tuple(sorted(G[v])) for v in range(n)], triangles


def all_cuts(n, neighborhoods):
    # Bit i belongs to vertex i; enumerate all assignments with bit 0 fixed to zero.
    cuts = np.arange(0, 1 << n, 2, dtype=np.uint32)
    for N in sorted(neighborhoods, key=len):
        mask = sum(1 << v for v in N)
        seen = cuts & mask
        cuts = cuts[(seen != 0) & (seen != mask)]
    return cuts


def affine(cuts, n):
    anchor = int(cuts[0])
    rows = cuts ^ anchor
    basis = []
    for i in reversed(range(1, n)):
        active = (rows & (1 << i)) != 0
        if active.any():
            row = int(rows[active.argmax()])
            basis.append((i, row))
            np.bitwise_xor(rows, np.uint32(row), out=rows, where=active)
    assert not rows.any()

    def reduce(z):
        for i, row in basis:
            if z & (1 << i):
                z ^= row
        return z

    residual = reduce(anchor)
    if not residual:
        return len(basis), None
    bit = residual & -residual
    support = [i for i in range(1, n) if reduce(1 << i) & bit]
    return len(basis), support


def verify_odd_equation(n, neighborhoods, support):
    # Independent SAT query: NAE on every neighborhood, root zero, proposed parity EVEN.
    with Solver(name="g3") as s:
        s.add_clause([-1])
        for N in neighborhoods:
            s.add_clause([i + 1 for i in N])
            s.add_clause([-(i + 1) for i in N])
        assert support
        acc = support[0] + 1
        for k, i in enumerate(support[1:]):
            b, out = i + 1, n + 1 + k
            for x, y in product(range(2), repeat=2):
                s.add_clause([(-acc if x else acc), (-b if y else b),
                              (out if x ^ y else -out)])
            acc = out
        s.add_clause([-acc])
        assert not s.solve()


def four_color(Ns):
    def var(v, c):
        return 4 * v + c + 1

    with Solver(name="g3") as s:
        for v, N in enumerate(Ns):
            xs = [var(v, c) for c in range(4)]
            s.add_clause(xs)
            for x, y in combinations(xs, 2):
                s.add_clause([-x, -y])
            t = min(len(N), 3)
            for S in combinations(range(4), t - 1):
                s.add_clause([var(u, c) for u in N for c in range(4) if c not in S])
        if not s.solve():
            return None
        pos = set(x for x in s.get_model() if x > 0)
        colors = [next(c for c in range(4) if var(v, c) in pos) for v in range(len(Ns))]
    assert all(len({colors[u] for u in N}) >= min(len(N), 3) for N in Ns)
    return colors


# Positive control from the question. Use Fano points 1..7, then zero-index.
control = [tuple(i - 1 for i in f) for f in combinations(range(1, 8), 3)
           if f != (1, 2, 3) and f[0] ^ f[1] ^ f[2] == 0] + [(0, 1, 3)]
cc = all_cuts(7, control)
d, L = affine(cc, 7)
assert L is not None
verify_odd_equation(7, control, L)
assert all(int(z) & 8 for z in cc)
print("Fano control: rooted cuts, affine dimension, verified odd support (zero-indexed):",
      len(cc), d, L)
print("Fixed midpoint:", junction, "labeled trees:", len(cases), "construction orbits:", len(reps))

stats = defaultdict(list)
filtered = Counter()
for arms in reps:
    weight = len(orbit(arms))
    status, Ns, triangles = open_disk(arms)
    if status != "disk":
        filtered[status] += weight
        continue
    n = len(Ns)
    cuts = all_cuts(n, Ns)
    if len(cuts):
        dim, L = affine(cuts, n)
        if L is not None:
            verify_odd_equation(n, Ns, L)
    else:
        dim, L = -1, None
    colors = four_color(Ns)
    if colors is not None:
        assert len(cuts) and L is None
        x, y = [sum((((c ^ colors[0]) >> k) & 1) << i for i, c in enumerate(colors))
                for k in (0, 1)]
        for z in (x, y, x ^ y):
            j = int(np.searchsorted(cuts, z))
            assert j < len(cuts) and int(cuts[j]) == z
    else:
        print("UNSAT instance: arms", arms, "bounded triangular faces", triangles,
              "open neighborhoods", Ns, "odd support", L)
    word = None if colors is None else "".join(map(str, colors))
    print("arms", arms, "weight", weight, "n", n, "cuts", len(cuts),
          "affdim", dim, "odd_support", L, "SAT witness", word)
    stats[n].append((weight, len(cuts), dim, L is not None, colors is not None))
print("Filtered fixed-midpoint trees:", dict(filtered))
for n, rows in sorted(stats.items()):
    print("n", n, "orbits", len(rows), "fixed-midpoint trees", sum(r[0] for r in rows),
          "cut range", (min(r[1] for r in rows), max(r[1] for r in rows)),
          "affine dimensions", dict(Counter(r[2] for r in rows)),
          "odd-parity orbits", sum(r[3] for r in rows), "SAT orbits", sum(r[4] for r in rows))
```
