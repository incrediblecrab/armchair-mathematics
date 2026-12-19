```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog

g6 = [
    "OBOGcSC_HG?R_??Gg?@?@",
    "OIOGcSC_HG?R_??Gc??_@",
    "O]?GOKG?[@GBG?C?__?C@",
    "OAOg_S?_cA?dK??KoCB??",
    "OIO__SC_cAOCK??K`_??X",
]
ticket_rows = [
    "2067 28a6 4919 5688 5914 8551 92a8 a642",
    "091d 191c 6262 6443 6688 8551 92a2 98a4",
    "1662 2163 494c 5213 6891 862c 9498 a984",
    "071c 071c 2887 52a2 6462 9161 9851 e888",
    "1aa2 2c38 470c 5382 5c42 8155 a071 a08d",
]
G = [nx.from_graph6_bytes(s.encode()) for s in g6]
tickets = [[int(x, 16) for x in row.split()] for row in ticket_rows]
ports, independent, six = [], [], []

for i, g in enumerate(G):
    assert set(g) == set(range(16)) and nx.check_planarity(g)[0]
    assert max(dict(g.degree()).values()) <= 3 and not any(nx.triangles(g).values())
    adj = [sum(1 << v for v in g[u]) for u in range(16)]
    ok = bytearray(1 << 16)
    ok[0] = 1
    for m in range(1, 1 << 16):
        b = m & -m
        ok[m] = ok[m ^ b] and not (adj[b.bit_length()-1] & (m ^ b))
    masks = [m for m, valid in enumerate(ok) if valid]
    assert max(int.bit_count(m) for m in masks) == 6
    independent.append(masks)
    six.append([m for m in masks if m.bit_count() == 6])
    ports.append(sorted(v for v, d in g.degree() if d == 2))
    assert all(m in six[i] for m in tickets[i])
    assert all(sum((m >> v) & 1 for m in tickets[i]) == 3 for v in g)
    print("patch", i+1, "ports", ports[i], "six-sets", len(six[i]))

def iso_bucket(h):
    deg = dict(h.degree())
    return tuple(sorted(tuple(sorted(Counter((d, deg[w]) for w, d in ds.items()).items()))
                        for _, ds in nx.all_pairs_shortest_path_length(h)))

attempts, planar, classes = Counter(), Counter(), Counter()
buckets, reps = defaultdict(list), []
for i in range(5):
    for j in range(i, 5):
        h = nx.disjoint_union(G[i], G[j])
        for k in range(2, 1 + min(len(ports[i]), len(ports[j]))):
            for a in combinations(ports[i], k):
                for b in permutations(ports[j], k):
                    edges = [(u, 16+v) for u, v in zip(a, b)]
                    h.add_edges_from(edges)
                    attempts[k] += 1
                    if nx.check_planarity(h)[0]:
                        planar[k] += 1
                        bucket = buckets[iso_bucket(h)]
                        if not any(nx.is_isomorphic(h, other) for other in bucket):
                            assert max(dict(h.degree()).values()) <= 3
                            assert not any(nx.triangles(h).values())
                            bucket.append(h.copy())
                            reps.append((i, j, a, b))
                            classes[k] += 1
                    h.remove_edges_from(edges)

print("by matching size: generated", dict(attempts), "planar", dict(planar),
      "unmarked isomorphism classes", dict(classes), "total", len(reps), flush=True)

def project(m, vertices):
    return sum(((m >> v) & 1) << t for t, v in enumerate(vertices))

def ticket_coupling(i, j, a, b):
    # The transportation LP for eight equiprobable tickets per side is
    # bipartite matching after scaling its row/column sums by eight.
    left = [project(m, a) for m in tickets[i]]
    right = [project(m, b) for m in tickets[j]]
    @lru_cache(None)
    def pair(used):
        t = used.bit_count()
        if t == 8:
            return ()
        for s in range(8):
            if not (used >> s) & 1 and not (left[t] & right[s]):
                tail = pair(used | (1 << s))
                if tail is not None:
                    return (s,) + tail
        return None
    return pair(0)

def verify(dist, i, j, a, b):
    assert all(p > 0 and x in six[i] and y in six[j]
               and not (project(x, a) & project(y, b)) for x, y, p in dist)
    assert sum(p for x, y, p in dist) == 1
    for v in range(16):
        assert sum(p for x, y, p in dist if (x >> v) & 1) == F(3, 8)
        assert sum(p for x, y, p in dist if (y >> v) & 1) == F(3, 8)

def full_lp(i, j, a, b):
    cols = [x | (y << 16) for x in six[i] for y in six[j]
            if not (project(x, a) & project(y, b))]
    if not cols:
        return None
    C = np.array([[1]*len(cols)] +
                 [[(m >> v) & 1 for m in cols] for v in range(32)], dtype=np.int8)
    res = linprog(np.zeros(len(cols)), A_eq=C, b_eq=[1]+[3/8]*32, method="highs-ds")
    if res.status == 2:
        return None  # Not an infeasibility certificate; handled separately.
    assert res.success, res.message
    idx = np.flatnonzero(res.x > 1e-10)
    # Recover the basic solution over Q; no floating result is accepted.
    from sympy import Matrix, Rational
    z, params = Matrix(C[:, idx].tolist()).gauss_jordan_solve(
        Matrix([1]+[Rational(3, 8)]*32))
    assert not params.rows
    return [(cols[t] & 65535, cols[t] >> 16, F(int(p.p), int(p.q)))
            for t, p in zip(idx, z) if p != 0]

certificates = {}
pending = []
print("Certificates: patch IDs are 1-based; a,b are local vertex labels in hex.")
print("An 8-digit permutation pairs successive left tickets with 0-based right tickets.")
for i, j, a, b in reps:
    key = (i+1, j+1, ''.join(format(u, 'x') for u in a), ''.join(format(v, 'x') for v in b))
    perm = ticket_coupling(i, j, a, b)
    if perm is not None:
        dist = [(tickets[i][t], tickets[j][s], F(1, 8)) for t, s in enumerate(perm)]
        enc = ''.join(map(str, perm))
    else:
        dist = full_lp(i, j, a, b)
        if dist is None:
            pending.append((i+1, j+1, a, b))
            continue
        enc = ' '.join(f'{x:04x}:{y:04x}:{p}' for x, y, p in dist)
    verify(dist, i, j, a, b)
    certificates[key] = dist
    print(*key, enc)
print("exact primal certificates", len(certificates), "pending separation", pending)
```
