```python
from collections import Counter
from itertools import combinations
import networkx as nx
import numpy as np

# Polynomial-basis field labels 0..15 modulo X^4+X+1.
# Label 16 is infinity; 17, not field label 0, is the paper's zero.
INF, ZERO = 16, 17
D = set(range(17))
x, y = np.array([(u, v) for u in range(17) for v in range(17) if u != v]).T

def multiply(u, v):
    r = 0
    while v:
        if v & 1:
            r ^= u
        v >>= 1
        u <<= 1
        if u & 16:
            u ^= 0x13
    return r

M = np.array([[multiply(u, v) for v in range(16)] for u in range(16)])
inv = [None] + [next(v for v in range(1, 16) if M[u, v] == 1) for u in range(1, 16)]
p7 = np.arange(16)
for _ in range(6):
    p7 = M[p7, np.arange(16)]

arrays, meta, signatures = [], [], []
c1, c2 = np.tril_indices(272, -1)
prefix = (1 << 2048) - 1
for i in range(17):
    labels = np.array(sorted(D - {i}))
    h = np.array([z if i == INF else 0 if z == INF else inv[z ^ i] for z in labels])
    interior = (x != i) & (y != i)
    rows, params = [], []
    for e in (1, 7):
        for t in range(1 if e == 1 else 16):
            vals = h if e == 1 else p7[h ^ t]
            assert sorted(vals) == list(range(16))
            chart = np.full(17, -1)
            chart[labels] = vals
            back = labels[np.argsort(vals)]
            u, v = chart[x[interior]], chart[y[interior]]
            pole = i if e == 1 else int(labels[h == t][0])
            for a in range(2, 16):
                row = np.full(272, ZERO, dtype=np.uint8)
                row[x == i] = y[x == i]
                row[interior] = back[M[1 ^ a, u] ^ M[a, v]]
                rows.append(row)
                params.append((i, e, t, a, pole, a if e == 1 else int(M[a, a])))
    A = np.stack(rows)
    assert len({r.tobytes() for r in A}) == len(A) == 238
    for z in range(17):
        want_row = sorted((D - {i, z}) | ({ZERO} if z != i else set()))
        want_col = [ZERO] * 16 if z == i else sorted(D - {i})
        assert np.all(np.sort(A[:, x == z], axis=1) == want_row)
        assert np.all(np.sort(A[:, y == z], axis=1) == want_col)
    # One bit per unordered pair of distinct cells: set iff their entries agree.
    packed = np.packbits(A[:, c1] == A[:, c2], axis=1, bitorder="little")
    sig = [int.from_bytes(r.tobytes(), "little") for r in packed]
    assert all(v.bit_count() == 17 * 120 for v in sig)
    signatures.append([(v & prefix, v) for v in sig])
    arrays.append(A.astype(np.int16))
    meta.append(params)

def required(i, k):
    return np.array([18*u + v for u in range(18) for v in range(18)
                     if u != i and v != k and u != v and (u, v) != (k, i)])

G = nx.Graph()
G.add_nodes_from((i, u) for i in range(17) for u in range(238))
injective = 0
edge_types, pole_tests, edges_per_pair = Counter(), Counter(), Counter()
for i, k in combinations(range(17), 2):
    target = required(i, k)
    assert len(target) == 272
    count = 0
    for u, (ha, sa) in enumerate(signatures[i]):
        for v, (hb, sb) in enumerate(signatures[k]):
            if (ha & hb) or (sa & sb):
                continue  # Two distinct cells have identical ordered outputs.
            injective += 1
            codes = 18 * arrays[i][u] + arrays[k][v]
            if not np.array_equal(np.sort(codes), target):
                continue
            G.add_edge((i, u), (k, v))
            count += 1
            m, n = meta[i][u], meta[k][v]
            edge_types[tuple(sorted((m[1], n[1])))] += 1
            pole_tests[(m[4] == n[4], M[m[5], n[5]] == 1)] += 1
    edges_per_pair[count] += 1

triangles = sum(nx.triangles(G).values()) // 3
best = max(nx.find_cliques(G), key=len)
print("arrays, cross-position pairs tested, injective pairs, Definition 2.17 edges:",
      len(G), 136 * 238**2, injective, G.number_of_edges())
print("edges per position-pair -> frequency:", dict(edges_per_pair))
print("edge exponent types:", dict(edge_types))
print("edges by (same pole, reciprocal effective coefficients):", dict(pole_tests))
print("degrees:", dict(Counter(d for _, d in G.degree())))
print("triangles, maximum clique size:", triangles, len(best))
print("clique witness (i,e,t,a):", [meta[i][u][:4] for i, u in sorted(best)])

# Measure how close the charts come at positions (0,infinity).
# Score = number of distinct REQUIRED ordered pairs seen, out of 272.
i, k = 0, INF
allowed = np.zeros(324, dtype=bool)
allowed[required(i, k)] = True
profiles = {}
for u, A in enumerate(arrays[i]):
    codes = np.sort(18*A + arrays[k], axis=1)
    first = np.ones(codes.shape, dtype=bool)
    first[:, 1:] = codes[:, 1:] != codes[:, :-1]
    scores = (first & allowed[codes]).sum(axis=1)
    for v, score in enumerate(scores):
        key = (meta[i][u][1], meta[k][v][1])
        hist, witness = profiles.setdefault(key, (Counter(), None))
        score = int(score)
        if not hist or score > max(hist):
            profiles[key] = (hist, (u, v))
        hist[score] += 1
for key, (hist, (u, v)) in sorted(profiles.items()):
    print("exponents, best score, multiplicity, witness:", key, max(hist),
          hist[max(hist)], meta[i][u][:4], meta[k][v][:4])
```
