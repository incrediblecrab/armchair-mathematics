```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import numpy as np

E = (1, 0, 0, 1)

@cache
def step(m, s):
    A, B, C, D = m
    if s == "a":
        n = (-A, B, -C, D)
    elif s == "b":
        n = (-A, A+B, -C, C+D)
    else:
        assert s == "c"
        n = (B, A, D, C)
    return n if (n[0] or n[1]) > 0 else tuple(-i for i in n)

@cache
def value(word):
    return step(value(word[:-1]), word[-1]) if word else E

def subwords(word):
    # Coxeter deletion implies the shortest retained subword for each
    # product is reduced, even if the input word is not reduced.
    out = {E: ""}
    for s in word:
        nxt = out.copy()
        for u, expr in out.items():
            v = step(u, s)
            if v not in nxt or len(expr) + 1 < len(nxt[v]):
                nxt[v] = expr + s
        out = nxt
    return out

def embedding(u, word):
    expr = subwords(word)[u]
    pos = []
    for s in expr:
        pos.append(word.index(s, pos[-1] if pos else 0) + 1)
    assert value("".join(word[k-1] for k in pos)) == u
    return pos

params = defaultdict(list)
topword = {}
for p, q, r, h in product(range(1, 5), range(1, 5), (1, 2), ("ab", "ba")):
    raw = "ab"*p + "c" + h*q + "c" + "ab"*r
    g = value(raw)
    gc = step(g, "c")
    words = subwords(raw + "c")
    assert abs(len(words[g]) - len(words[gc])) == 1
    w = max((g, gc), key=lambda u: len(words[u]))
    params[w].append((p, q, r, h))
    topword[w] = words[w]

stats = Counter()
dims, sizes, largest_defects = [], [], []
certificate = None

for w, word in topword.items():
    I = subwords(word)
    L = {u: len(expr) for u, expr in I.items()}
    dim = L[w] - 1
    lift = {}
    for u in I:
        uc = step(u, "c")
        assert uc in I and abs(L[u] - L[uc]) == 1
        lift[u] = u if L[u] > L[uc] else uc
    V = sorted(set(lift.values()), key=lambda u: (L[u], u))
    idx = {u: i for i, u in enumerate(V)}
    assert len(I) == 2*len(V) and V[-1] == w
    for A, B, C, D in V:
        assert A*D - B*C == (-1)**L[(A,B,C,D)]

    # Each dot product is a trace multiplied by det(u). Bound it before
    # using int64, so that a zero test is exact.
    bound = max(abs(k) for u in V for k in u)
    assert 4*bound**2 < 2**63
    M = np.array(V, dtype=np.int64)
    lens = np.array([L[u] for u in V], dtype=np.int64)
    adj = [[] for _ in V]
    for j, (a, b, c, d) in enumerate(V):
        opposite = ((lens[:j] - lens[j]) % 2 == 1)
        direct = opposite & (M[:j] @ (d, -c, -b, a) == 0)
        twisted = ~opposite & (M[:j] @ (c, -d, -a, b) == 0)
        for mask, tag in ((direct, "direct"), (twisted, "via_c")):
            for i in np.flatnonzero(mask).tolist():
                assert L[V[i]] < L[V[j]]
                adj[i].append((j, tag))
                adj[j].append((i, tag))
                stats[tag + "_edges"] += 1

    degree = [len(row) for row in adj]
    defect = [d - dim for d in degree]
    assert min(defect) >= 0 and defect[-1] == 0

    # Independent full-interval check: every single deletion of a reduced
    # word gives a downward reflection edge, not necessarily a cover.
    full_degree = Counter()
    covers = {}
    for u, expr in I.items():
        down = {value(expr[:k] + expr[k+1:]) for k in range(len(expr))}
        assert len(down) == L[u] and all(v in I and L[v] < L[u] for v in down)
        full_degree[u] += len(down)
        full_degree.update(down)
        covers[u] = [v for v in down if L[v] + 1 == L[u]]
        if lift[u] == u:
            actual = {V[j] for j, _ in adj[idx[u]] if L[V[j]] < L[u]}
            assert actual == {lift[v] for v in down} - {u}
    assert all(full_degree[u] - L[w] == defect[idx[lift[u]]] for u in I)

    # Propagate positive witnesses through full Bruhat covers, independent
    # of the quotient adjacency matrix. Both lifts have the same defect.
    above = {v: v for i, v in enumerate(V) if defect[i] > 0}
    for v in sorted(I, key=L.get, reverse=True):
        if v in above:
            for u in covers[v]:
                above.setdefault(u, above[v])

    dims.append(dim)
    sizes.append(len(V))
    largest_defects.append(max(defect))
    stats["top_x_pairs"] += len(V)
    stats["regular_tops"] += int(max(defect) == 0)
    stats["positive_x"] += sum(d > 0 for d in defect)
    stats["zero_x"] += defect.count(0)
    exposed = 0
    for i, x in enumerate(V):
        if defect[i] != 0:
            continue
        hits = [(j, tag) for j, tag in adj[i]
                if L[V[j]] > L[x] and defect[j] > 0]
        if x not in above:
            assert not hits
            continue
        exposed += 1
        if hits:
            stats["detected_by_upward_neighbor"] += 1
            if all(tag == "via_c" for _, tag in hits):
                stats["detectable_only_via_c"] += 1
            continue
        stats["counterexamples"] += 1
        if certificate is None:
            z = above[x]
            certificate = {
                "parameters_(p,q,r,h_base)": params[w],
                "quotient_dimension": dim,
                "quotient_vertices": len(V),
                "w_x_z_(word,matrix,length,full_degree,defect)": [
                    (I[v], v, L[v], full_degree[v], full_degree[v]-L[w])
                    for v in (w, x, z)],
                "x_in_z_positions_1_based": embedding(x, I[z]),
                "z_in_w_positions_1_based": embedding(z, I[w]),
                "all_neighbors_of_x_(word,direction,test,quotient_degree,defect)": [
                    (I[V[j]], "up" if L[V[j]] > L[x] else "down",
                     tag, degree[j], defect[j]) for j, tag in sorted(adj[i])]
            }
    stats["zero_x_with_positive_above"] += exposed
    stats["tops_with_zero_x_and_positive_above"] += int(exposed > 0)

print("parameter_tuples", sum(map(len, params.values())), "distinct_tops", len(params))
print("quotient_dimension_range", (min(dims), max(dims)),
      "quotient_ideal_size_range", (min(sizes), max(sizes)),
      "maximum_defect", max(largest_defects))
for key in ("top_x_pairs", "regular_tops", "positive_x", "zero_x",
            "direct_edges", "via_c_edges", "tops_with_zero_x_and_positive_above",
            "zero_x_with_positive_above", "detected_by_upward_neighbor",
            "detectable_only_via_c", "counterexamples"):
    print(key, stats[key])
if certificate is not None:
    for key, val in certificate.items():
        print(key, val)
```
