```python
from itertools import permutations, combinations
from collections import Counter
from time import monotonic
import numpy as np

V = tuple(range(9))
E = list(combinations(V, 2))
types = [(9,), (6, 3), (5, 4), (3, 3, 3)]

def inverse(p):
    q = [0] * 9
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)

def cycles(p):
    seen, out = set(), []
    for i in V:
        if i not in seen:
            c, j = [], i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = p[j]
            out.append(tuple(c))
    return tuple(out)

factors, counts = [], Counter()
for p in permutations(V):
    if any(p[p[i]] == i for i in V) or p > inverse(p):
        continue
    factors.append(p)
    counts[tuple(sorted(map(len, cycles(p)), reverse=True))] += 1
assert [counts[t] for t in types] == [20160, 10080, 9072, 1120]
F = np.array(factors, dtype=np.int8)
index = {p: i for i, p in enumerate(factors)}

edge = np.full((9, 9), -1, dtype=np.int16)
for e, (u, v) in enumerate(E):
    edge[u, v] = edge[v, u] = e

lut = np.full((36, 36, 2), -1, dtype=np.int16)
nt = adj = dis = 0
for e, f in combinations(range(36), 2):
    if set(E[e]).intersection(E[f]):
        lut[e, f, :] = lut[f, e, :] = nt
        nt += 1
        adj += 1
    else:
        lut[e, f, :] = lut[f, e, :] = (nt, nt + 1)
        nt += 2
        dis += 2
assert (adj, dis, nt) == (252, 756, 1008)

src = np.arange(9)
edges = edge[src, F]
backward = src > F
a, b = np.array(list(combinations(V, 2))).T
T = lut[edges[:, a], edges[:, b], (backward[:, a] ^ backward[:, b]).astype(np.int8)]
assert T.min() == 0 and T.max() == 1007
assert np.all(np.diff(np.sort(T, axis=1), axis=1) > 0)
print("factor counts", [(t, counts[t]) for t in types],
      "tokens", (adj, dis), "tokens per factor", T.shape[1], flush=True)

def certificate(ids):
    assert len(ids) == 28 and np.all(np.bincount(T[ids].ravel(), minlength=nt) == 1)
    W = np.zeros((37, 37), dtype=np.int16)
    W[0, :9] = 1
    for e, (u, v) in enumerate(E, 1):
        W[e, u], W[e, v] = 1, -1
    for j, i in enumerate(ids, 9):
        for u, v in enumerate(factors[i]):
            W[1 + edge[u, v], j] = 1 if u < v else -1
    I = np.eye(37, dtype=np.int16)
    assert np.array_equal(W @ W.T, 9 * I)
    assert np.array_equal(abs(W) @ abs(W).T, 7 * I + 2)
    signs = np.tile([1, -1], 37)
    A = (W.repeat(2, 0).repeat(2, 1) == np.outer(signs, signs)).astype(np.int16)
    I = np.eye(74, dtype=np.int16)
    P = I[np.arange(74) ^ 1]
    G = 8 * I + 1 - P
    assert np.all(A.sum(0) == 9) and np.all(A.sum(1) == 9)
    assert np.array_equal(A @ A.T, G) and np.array_equal(A.T @ A, G)
    print("SOLUTION", [cycles(factors[i]) for i in ids], flush=True)
    print("74 x 74 lift: all margins 9; both Gram matrices exactly 8I+J-P,"
          " with P pairing i and i xor 1", flush=True)

def bits(flags):
    return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")

def run(typ):
    p, start = [], 0
    for length in typ:
        p.extend(list(range(start + 1, start + length)) + [start])
        start += length
    p = min(tuple(p), inverse(p))
    root = index[p]

    # In a completed cover, |W||W|^T = 7I+2J and WW^T = 9I.
    # The square matrices have the same respective column Gram identities
    # (|W| has constant margins). Hence any two factor columns share exactly
    # two edges, one directed the same way and one oppositely. This is a
    # necessary completion test, not a symmetry assumption on the cover.
    admissible = ((F == p).sum(1) == 1) & ((F == inverse(p)).sum(1) == 1)
    ids = np.flatnonzero(admissible)
    local, tokens = F[ids], T[ids]
    m = len(ids)
    inc = np.zeros((nt, m), dtype=bool)
    inc[tokens, np.arange(m)[:, None]] = True
    domains = [int.from_bytes(row.tobytes(), "little")
               for row in np.packbits(inc, axis=1, bitorder="little")]
    del inc
    arcs = [[bits(local[:, u] == v) for v in V] for u in V]
    tokenbits = [1 << t for t in range(nt)]
    masks = [sum(tokenbits[t] for t in row) for row in tokens]
    rootmask = sum(tokenbits[t] for t in T[root])
    order = sorted((t for t in range(nt) if not rootmask & tokenbits[t]),
                   key=lambda t: (domains[t].bit_count(), t))
    neighbors = {}
    def compatible(i):
        if i not in neighbors:
            seen = twice = rev = revtwice = 0
            for u, v in enumerate(factors[int(ids[i])]):
                x, y = arcs[u][v], arcs[v][u]
                twice |= seen & x
                revtwice |= rev & y
                seen |= x
                rev |= y
            neighbors[i] = (seen & ~twice) & (rev & ~revtwice)
        return neighbors[i]

    visits = Counter()
    path = []
    deadline = monotonic() + 62
    def dfs(pool, uncovered):
        d = len(path) + 1
        visits[d] += 1
        if monotonic() >= deadline:
            raise TimeoutError
        if uncovered == 0:
            return [root] + [int(ids[i]) for i in path]
        if pool.bit_count() < 28 - d:
            return None
        best, choices = m + 1, 0
        for t in order:
            if uncovered & tokenbits[t]:
                options = pool & domains[t]
                n = options.bit_count()
                if n == 0:
                    return None
                if n < best:
                    best, choices = n, options
        while choices:
            bit = choices & -choices
            choices ^= bit
            i = bit.bit_length() - 1
            assert uncovered & masks[i] == masks[i]
            path.append(i)
            sol = dfs(pool & compatible(i), uncovered ^ masks[i])
            if sol is not None:
                return sol
            path.pop()
        return None

    print("pin", cycles(p), "compatible factors", m,
          "minimum initial domain", domains[order[0]].bit_count(), flush=True)
    try:
        sol = dfs((1 << m) - 1, ((1 << nt) - 1) ^ rootmask)
    except TimeoutError:
        print(typ, "TIMEOUT; partial node counts", sorted(visits.items()), flush=True)
        return "TIMEOUT"
    if sol is not None:
        certificate(sol)
        return "FOUND"
    print(typ, "EXHAUSTED; node counts by number selected", sorted(visits.items()),
          flush=True)
    return "EXHAUSTED"

status = {}
for typ in types:
    status[typ] = run(typ)
    if status[typ] == "FOUND":
        break
print("FINAL STATUS", status, flush=True)
```
