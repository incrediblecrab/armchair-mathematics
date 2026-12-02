```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, groupby
from math import comb, factorial
from time import monotonic

import networkx as nx
import numpy as np
import sympy as sp

start = monotonic()
GM = nx.algorithms.isomorphism.GraphMatcher

# Root at vertex 0. Its four neighbors induce A; its five nonneighbors
# induce B. The missing bipartite edges have prescribed row/column sums.
atlas = nx.graph_atlas_g()
small = {}
for n in (4, 5):
    small[n] = []
    for h in atlas:
        if len(h) != n:
            continue
        h = nx.convert_node_labels_to_integers(h)
        autos = [tuple(f[i] for i in range(n))
                 for f in GM(h, h).isomorphisms_iter()]
        small[n].append((h, autos))

masks = [[s for s in range(32) if s.bit_count() == d] for d in range(6)]

def matrices(rs, cs, rows=()):
    i = len(rows)
    if i == 4:
        assert not any(cs)
        yield rows
        return
    for s in masks[rs[i]]:
        ds = tuple(c - ((s >> j) & 1) for j, c in enumerate(cs))
        if min(ds) >= 0 and max(ds) <= 3 - i:
            yield from matrices(rs, ds, rows + (s,))

graphs = []
buckets = defaultdict(list)
for A, autA in small[4]:
    rs = tuple(3 - A.degree(i) for i in range(4))
    for B, autB in small[5]:
        cs = tuple(4 - B.degree(i) for i in range(5))
        if sum(rs) != sum(cs):
            continue
        maps = [[sum(1 << p[j] for j in range(5) if s & (1 << j))
                 for s in range(32)] for p in autB]
        seen = set()
        for rows in matrices(rs, cs):
            if rows in seen:
                continue
            for b in maps:
                w = tuple(b[s] for s in rows)
                seen.update(tuple(w[i] for i in p) for p in autA)
            h = nx.Graph()
            h.add_nodes_from(range(10))
            h.add_edges_from((0, i + 1) for i in range(4))
            h.add_edges_from((i + 1, j + 1) for i, j in A.edges)
            h.add_edges_from((i + 5, j + 5) for i, j in B.edges)
            h.add_edges_from((i + 1, j + 5) for i, s in enumerate(rows)
                             for j in range(5) if s & (1 << j))
            if not nx.is_connected(h):
                continue
            assert all(d == 4 for _, d in h.degree)
            key = tuple(sorted(nx.triangles(h).values()))
            if not any(nx.is_isomorphic(h, k) for k in buckets[key]):
                buckets[key].append(h)
                graphs.append(h)

# Independent census check by labeled degree-sequence enumeration.
@cache
def labeled(ds):
    if not ds or ds[0] == 0:
        return 1
    d, rest = ds[0], ds[1:]
    total = 0
    for js in combinations([i for i, a in enumerate(rest) if a], d):
        new = list(rest)
        for i in js:
            new[i] -= 1
        total += labeled(tuple(sorted(new, reverse=True)))
    return total

mass = sum(factorial(10) // sum(1 for _ in GM(h, h).isomorphisms_iter())
           for h in graphs)
# The only disconnected possibility is two copies of K5.
assert mass == labeled((4,) * 10) - comb(10, 5) // 2
print("connected classes, labeled mass:", len(graphs), mass, flush=True)

M = 20
N = 1 << M
ALL = np.arange(N, dtype=np.int32)
t = sp.Symbol("t")

def edge_list(h):
    return sorted(tuple(sorted(e)) for e in h.edges)

def gamma(h):
    edges = edge_list(h)
    bit = {e: 1 << i for i, e in enumerate(edges)}
    tree = nx.minimum_spanning_tree(h)
    even = np.array([0], dtype=np.int32)
    for u, v in edges:
        if tree.has_edge(u, v):
            continue
        path = nx.shortest_path(tree, u, v)
        c = bit[u, v]
        for a, b in zip(path, path[1:]):
            c |= bit[tuple(sorted((a, b)))]
        even = np.concatenate((even, even ^ c))
    assert len(even) == len(np.unique(even)) == 2048

    # core[R] is the union of all cycles in R; count[R] is 2^nullity(R).
    core = np.zeros(N, dtype=np.int32)
    count = np.zeros(N, dtype=np.uint16)
    core[even] = even
    count[even] = 1
    for i in range(M):
        a = core.reshape(-1, 2, 1 << i)
        b = count.reshape(-1, 2, 1 << i)
        a[:, 1, :] |= a[:, 0, :]
        b[:, 1, :] += b[:, 0, :]
    flats = ALL[core == ALL]  # remaining-edge masks R = E \ F
    sizes = count[flats]
    index = np.full(N, -1, dtype=np.int32)
    index[0] = 0

    # D[p] and A[p]: suffix counts conditional on previous label p,
    # after a descent or ascent, respectively. A=0 at the empty suffix
    # enforces the final descent. Counts fit: even 20! / 9! < 2^63.
    D = np.ones((M, 1, 1), dtype=np.int64)
    A = np.zeros_like(D)
    for j in range(1, 12):
        R = flats[sizes == (1 << j)]
        n = len(R)
        index[R] = np.arange(n, dtype=np.int32)

        # Build a greedy spanning forest and its fundamental-cycle basis
        # simultaneously for all remaining graphs of nullity j.
        basis = np.empty((j, n), dtype=np.int32)
        used = np.zeros(n, dtype=np.intp)
        forest = np.zeros(n, dtype=np.int32)
        for e in range(M):
            add = R & (1 << e)
            cycle = core[forest | add]  # zero or the unique new cycle
            ii = np.flatnonzero(cycle)
            basis[used[ii], ii] = cycle[ii]
            used[ii] += 1
            forest |= np.where(cycle == 0, add, 0)
        assert np.all(used == j)

        old = D.shape[2]
        width = 1 + j // 2
        desc = np.zeros((n, width), dtype=np.int64)
        newA = np.empty((M, n, width), dtype=np.int64)
        newD = np.zeros_like(newA)
        for e in range(M):
            b = 1 << e
            cls = R.copy()
            for cycle in basis:
                cls &= np.where((cycle & b) != 0, cycle, ~cycle)
            # Retain exactly one outgoing cover per column class.
            ii = np.flatnonzero((cls & (2 * b - 1)) == b)
            child = R[ii] ^ cls[ii]
            ci = index[child]
            assert np.all(ci >= 0) and np.all(count[child] == 1 << (j - 1))
            newA[e] = desc
            desc[ii, :old] += D[e, ci, :]
            take = min(old, width - 1)
            newD[e, ii, 1:1 + take] = A[e, ci, :take]
            if take < old:
                assert not A[e, ci, take:].any()

        if j == 11:
            assert n == 1 and R[0] == N - 1
            # A sentinel larger than every edge gives no initial ascent.
            return tuple(map(int, desc[0])), len(flats)
        asc = np.zeros_like(desc)
        for e in reversed(range(M)):
            both = newA[e] + asc
            asc += newD[e]
            newD[e] = both
        A, D = newA, newD

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    q = p.sqf_part()
    dz = int(q.eval(0) == 0)
    if dz:
        q = q.exquo(sp.Poly(t, t, domain=sp.QQ))
    seq = q.sturm()
    vm = variations(s.LC() * (-1)**int(s.degree()) for s in seq)
    v0 = variations(s.eval(0) for s in seq)
    vp = variations(s.LC() for s in seq)
    return int(p.degree()), int(q.degree()) + dz, dz, vm, v0, vp

def scaled_value(g, f):
    u, v = f.numerator, f.denominator
    z, h = g[-1], 1
    for a in reversed(g[:-1]):
        h *= v
        z = z*u + a*h
    return z

rows, flatcounts, stats = [], [], Counter()
for i, h in enumerate(graphs):
    g, nf = gamma(h)
    d, sd, zero, vm, v0, vp = sturm(g)
    stats[d, sd, zero, vm, v0, vp] += 1
    rows.append(g)
    flatcounts.append(nf)
    if vm - v0 + zero != sd:
        print("CANDIDATE index, edges, G ascending, flats, Sturm:",
              i, edge_list(h), g, nf, (d, sd, zero, vm, v0, vp), flush=True)
        break
    if i == 0:
        print("reference edges, G ascending, flats:", edge_list(h), g, nf, flush=True)
    if (i + 1) % 10 == 0:
        print("completed:", i + 1, "elapsed seconds:", round(monotonic()-start, 1),
              flush=True)
else:
    print("CENSUS:", len(rows), "distinct G:", len(set(rows)),
          "flat count range:", (min(flatcounts), max(flatcounts)))
    print("(degree, squarefree degree, zero root, V(-inf), V(0), V(+inf)):",
          dict(stats))
    print("coefficient ranges:", [(min(c), max(c)) for c in zip(*rows)])

    # Seek a short additional certificate shared by the entire census.
    if all(len(g) == 6 and g[0] > 0 and g[5] > 0 for g in rows):
        grid = sorted({Fraction(-a, b) for a in range(1, 9) for b in range(1, 257)})
        common = []
        for f in grid:
            zs = [scaled_value(g, f) for g in rows]
            if min(zs) > 0 or max(zs) < 0:
                common.append((1 if min(zs) > 0 else -1, f))
        cuts = []
        for sign, block in groupby(common, key=lambda x: x[0]):
            if sign == (-1)**len(cuts):
                cuts.append(min((f for _, f in block),
                                key=lambda f: abs(f.numerator) + f.denominator))
                if len(cuts) == 4:
                    break
        if len(cuts) == 4:
            print("common interior cuts:", list(map(str, cuts)))
            print("minimum signed denominator-cleared margins:",
                  [min((-1)**i * scaled_value(g, f) for g in rows)
                   for i, f in enumerate(cuts)])
```
