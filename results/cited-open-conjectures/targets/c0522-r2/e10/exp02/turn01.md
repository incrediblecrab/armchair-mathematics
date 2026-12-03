```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial, prod
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

@lru_cache(None)
def outer_graphs(degrees):
    # All labeled simple graphs on the eight distance-two vertices.
    d, rows, out = list(degrees), [0] * 8, []
    def visit(i):
        if i == 8:
            out.append(tuple(rows))
            return
        if max(d[i:]) > 7 - i:
            return
        choices = [j for j in range(i + 1, 8) if d[j]]
        for js in combinations(choices, d[i]):
            mask = sum(1 << j for j in js)
            rows[i] ^= mask
            for j in js:
                d[j] -= 1
                rows[j] ^= 1 << i
            visit(i + 1)
            for j in js:
                d[j] += 1
                rows[j] ^= 1 << i
            rows[i] ^= mask
    visit(0)
    return out

roots, buckets = [], defaultdict(list)
def record(rows):
    assert all(r.bit_count() == 4 for r in rows)
    assert all((rows[i] >> j) & 1 or rows[i] & rows[j]
               for i, j in combinations(range(13), 2))
    sig = tuple(sorted(tuple(sorted(((r >> j) & 1, (r & rows[j]).bit_count())
                                    for j in range(13) if j != i))
                       for i, r in enumerate(rows)))
    g = nx.Graph()
    g.add_nodes_from(range(13))
    g.add_edges_from((i, j) for i, r in enumerate(rows) for j in bits(r) if i < j)
    if not any(nx.is_isomorphic(g, h) for h in buckets[sig]):
        buckets[sig].append(g)
        roots.append((rows, g))

# Fix N(0)={1,2,3,4}. Its internal graph has at most two edges:
# at least eight of its twelve remaining incidences must go outside.
labeled_fixed = 0
for inner in [(), ((0, 1),), ((0, 1), (2, 3)), ((0, 1), (0, 2))]:
    B = [0] * 4
    for i, j in inner:
        B[i] |= 1 << j
        B[j] |= 1 << i
    actions = []
    for p in permutations(range(4)):
        if {tuple(sorted((p[i], p[j]))) for i, j in inner} == set(inner):
            actions.append([sum(1 << p[i] for i in bits(m)) for m in range(16)])
    excess = 4 - 2 * len(inner)
    multi = [m for m in range(1, 16) if m.bit_count() >= 2]
    for q in range(excess + 1):
        for ms in combinations_with_replacement(multi, q):
            if sum(m.bit_count() - 1 for m in ms) != excess:
                continue
            singles = [3 - B[i].bit_count() - sum((m >> i) & 1 for m in ms)
                       for i in range(4)]
            if min(singles) < 0:
                continue
            types = tuple(sorted(list(ms) + [1 << i for i in range(4)
                                              for _ in range(singles[i])]))
            assert len(types) == 8
            orbit = {tuple(sorted(a[m] for m in types)) for a in actions}
            if types != min(orbit):
                continue
            weight = ((24 // len(actions)) * len(orbit) * factorial(8)
                      // prod(factorial(n) for n in Counter(types).values()))
            types = sorted(types, key=lambda m: (m.bit_count(), m))
            union = [0] * 256
            for m in range(1, 256):
                union[m] = union[m & (m - 1)] | types[(m & -m).bit_length() - 1]
            need = []
            for m in types:
                reached = m
                for i in bits(m):
                    reached |= B[i]
                need.append(15 & ~reached)
            pairs = [(i, j) for i, j in combinations(range(8), 2)
                     if not types[i] & types[j]]
            first = (30,) + tuple(1 | (B[i] << 1) |
                                  sum(1 << (5 + x) for x in range(8) if types[x] >> i & 1)
                                  for i in range(4))
            for c in outer_graphs(tuple(4 - m.bit_count() for m in types)):
                if any(need[x] & ~union[c[x]] for x in range(8)):
                    continue
                if any(not (c[i] >> j & 1 or c[i] & c[j]) for i, j in pairs):
                    continue
                labeled_fixed += weight
                record(first + tuple((m << 1) | (r << 5) for m, r in zip(types, c)))

GM = nx.algorithms.isomorphism.GraphMatcher
labeled = sum(factorial(13) // sum(1 for _ in GM(g, g).isomorphisms_iter())
              for _, g in roots)
assert roots and labeled == comb(12, 4) * labeled_fixed
print("diameter-two quartic roots: classes, labeled, fixed-N(0):",
      len(roots), labeled, labeled_fixed, flush=True)

powers = [3**i for i in range(13)]
full = 3**13 - 1
weight = np.array([0], dtype=np.int8)
for _ in range(13):
    weight = np.concatenate((weight, weight + 1, weight + 2))
A = np.flatnonzero(weight == 12)

@lru_cache(None)
def pair_profiles(i, j):
    return A[(A // powers[i] % 3 == 1) & (A // powers[j] % 3 == 1)]

def matching_table(rows):
    # Pivot on one labeled copy in the highest occupied fiber.
    # Even the unrestricted count 25!! fits in int64.
    P = np.zeros(full + 1, dtype=np.int64)
    P[0] = 1
    for i, s in enumerate(powers):
        for d in (1, 2):
            dest = P[d*s:(d+1)*s]
            src = P[(d-1)*s:d*s]
            for j in range(i):
                if rows[i] >> j & 1:
                    continue
                step = powers[j]
                u, v = dest.reshape(-1, 3, step), src.reshape(-1, 3, step)
                u[:, 1, :] += v[:, 0, :]
                u[:, 2, :] += 2 * v[:, 1, :]
    return P

def digits(a):
    return tuple(int(a // s % 3) for s in powers)

extensions, rejected, margins = Counter(), Counter(), Counter()
survivors, sharp = [], None
for rows, g in roots:
    P = matching_table(rows)
    assert P[full] > 0
    bad = int(np.count_nonzero((P[full - A] > 0) & (P[A] == 0)))
    extensions[bad] += 1
    edges = sorted(((rows[i] & rows[j]).bit_count(), i, j)
                   for i, j in combinations(range(13), 2) if not (rows[i] >> j & 1))
    assert len(edges) == 52 and edges[0][0] == 1
    witnesses = []
    for rank, (codegree, i, j) in enumerate(edges, 1):
        a = pair_profiles(i, j)
        eligible = (P[full-a] > 0) & (P[a] > 0)
        used = P[a - powers[i] - powers[j]]
        gap = P[a] - used
        assert np.all(gap >= 0)
        hit = np.flatnonzero(eligible & (gap == 0))
        if hit.size:
            witnesses.append((i, j, digits(a[hit[0]])))
            continue
        rejected[rank, codegree] += 1
        if np.any(eligible):
            margin = int(gap[eligible].min())
            margins[margin] += 1
            if sharp is None or margin < sharp[0]:
                z = np.flatnonzero(eligible & (gap == margin))[0]
                t = int(a[z])
                sharp = (margin, nx.to_graph6_bytes(g, header=False).strip().decode(),
                         (i, j), digits(t), int(P[t]), int(used[z]), int(P[full-t]), bad)
        break
    else:
        survivors.append((nx.to_graph6_bytes(g, header=False).strip().decode(),
                          bad, witnesses))

print("weight-12 profiles; profiles with designated endpoints single:",
      len(A), len(pair_profiles(0, 1)))
print("extension-violation profiles per root -> classes:", sorted(extensions.items()))
print("first uncovered (pair rank, codegree) -> classes:", sorted(rejected.items()))
print("minimum eligible deletion count for first uncovered pair -> classes:",
      sorted(margins.items()))
print("sharpest (gap, graph6, root pair, profile, P, P_using_edge, P_complement, violations):",
      sharp)
print("roots covering every pair (graph6, extension violations, witnesses):", survivors)
```
