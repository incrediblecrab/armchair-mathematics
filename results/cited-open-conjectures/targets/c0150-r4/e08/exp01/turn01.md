```python
import itertools as it
import math
import tempfile
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache

import numpy as np

p = 998244353
U, H = 27940136, 11359761
N = U + H

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, min(n, 11) + 1):
        for rest in partitions(n - s, s):
            yield (s,) + rest

def groups(part):
    return tuple(Counter(part).items())

first, count, children = {}, {}, []

@cache
def choices(s, m):
    return np.array(list(it.combinations_with_replacement(range(count[s]), m)),
                    dtype=np.int32).reshape(-1, m)

for n in range(1, 13):
    first[n] = len(children)
    for part in partitions(n - 1):
        gs = groups(part)
        for selection in it.product(*(choices(s, m) for s, m in gs)):
            children.append(tuple(first[s] + int(i)
                                  for ((s, m), inds) in zip(gs, selection)
                                  for i in inds))
    count[n] = len(children) - first[n]
assert list(count.values()) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]

@cache
def rooted(i):
    return tuple(sorted(rooted(j) for j in children[i]))

@cache
def forests(tree):
    # Key: (order of root component, orders of all other components).
    tab = {(1, ()): 1}
    for child in tree:
        nxt = defaultdict(int)
        for (a, left), x in tab.items():
            for (b, right), y in forests(child).items():
                other = left + right
                nxt[a, tuple(sorted(other + (b,)))] += x * y
                nxt[a + b, tuple(sorted(other))] -= x * y
        tab = nxt
    return tab

def centered(a):
    return np.where(a > p // 2, a - p, a)

z = np.arange(1, 25, dtype=np.int64)

def point_data(q):
    den = [(1 - pow(q, k, p)) % p for k in range(1, 25)]
    D = math.prod(den) % p
    assert D
    h = [pow(d, -1, p) for d in den]

    # Sum_i w_i z_i^k = L(z^(k+1)), 0 <= k <= 23.
    A = [[pow(i, k, p) for i in range(1, 25)] + [h[k]] for k in range(24)]
    for k in range(24):
        j = next(j for j in range(k, 24) if A[j][k])
        A[k], A[j] = A[j], A[k]
        inv = pow(A[k][k], -1, p)
        line = A[k] = [v * inv % p for v in A[k]]
        for j in range(24):
            if j != k:
                c = A[j][k]
                A[j] = [(x - c * y) % p for x, y in zip(A[j], line)]
    weights = [row[-1] for row in A]
    assert all(sum(w * pow(i, k, p) for i, w in enumerate(weights, 1)) % p == h[k]
               for k in range(24))
    w = np.array(weights, dtype=np.int64)
    wc = centered(w)
    G = np.empty((len(children), 24), dtype=np.int64)
    B = np.empty_like(G)
    P = np.empty(len(children), dtype=np.int64)
    for i, kids in enumerate(children):
        g = np.ones(24, dtype=np.int64)
        for j in kids:
            g = g * B[j] % p
        G[i] = g                         # F_i(z)/z
        P[i] = (centered(g) @ wc) % p
        B[i] = (P[i] - z * g) % p

    # Independent edge-inclusion/exclusion check of the rooted evaluator.
    for i in range(first[7]):
        exact = sum(a * math.prod(h[k - 1] for k in (b,) + rest)
                    for (b, rest), a in forests(rooted(i)).items())
        assert exact % p == P[i]

    right = {s: centered(B[first[s]:first[s] + count[s]] * w % p)
             for s in range(1, 12)}
    Fhalf = G[first[12]:] * z % p
    right[12] = centered(-Fhalf * w % p)
    print("q, D24(q) mod p:", q, D, flush=True)
    return G, B, P, right

data = {q: point_data(q) for q in (3, 9)}

# A unique-centroid ID stores a size profile, a mixed-radix rank for all
# but its last branch, and the index of its last branch. Unused IDs are skipped.
blocks = []
base = 0
for part in partitions(23):
    s, gs = part[-1], groups(part[:-1])
    nr = math.prod(len(choices(t, m)) for t, m in gs)
    blocks.append((base, nr, s, gs))
    base += nr * count[s]
joinbase = base
blocks.append((base, count[12], 12, ()))
assert base + count[12] ** 2 < 2**32
bases = [b[0] for b in blocks]

@cache
def group_values(q, s, m):
    B = data[q][1]
    inds = choices(s, m)
    g = B[first[s] + inds[:, 0]]
    for k in range(1, m):
        g = g * B[first[s] + inds[:, k]] % p
    return g

def left_rows(q, s, gs, rows):
    if s == 12:
        return centered(data[q][0][first[12] + rows]), rows
    rank = rows
    g = np.ones((len(rows), 24), dtype=np.int64)
    low = np.zeros(len(rows), dtype=np.int64)
    for t, m in reversed(gs):
        inds = choices(t, m)
        rank, d = np.divmod(rank, len(inds))
        g = g * group_values(q, t, m)[d] % p
        if t == s:
            low = inds[d, -1]
    return centered(g), low

with tempfile.TemporaryFile() as tmp:
    tmp.truncate(8 * N)
    rec = np.memmap(tmp, dtype=np.uint64, mode="r+", shape=(N,))
    pos = 0
    for base, nr, s, gs in blocks:
        if s == 12:
            assert pos == U
            print("unique-centroid trees:", pos, flush=True)
        C = count[s]
        cols = np.arange(C, dtype=np.int64)
        step = min(2048, max(1, 200000 // C))
        R = data[3][3][s]
        for lo in range(0, nr, step):
            rows = np.arange(lo, min(lo + step, nr), dtype=np.int64)
            L, low = left_rows(3, s, gs, rows)
            # Absolute dot product <= 24*(p//2)^2; even adding P_A*P_B fits int64.
            v = L @ R.T
            if s == 12:
                pv = data[3][2][first[12]:]
                v += pv[rows, None] * pv[None, :]
            v %= p
            ids = base + rows[:, None] * C + cols
            packed = (v.astype(np.uint64) << np.uint64(32)) | ids.astype(np.uint64)
            packed = packed[cols >= low[:, None]]
            rec[pos:pos + len(packed)] = packed
            pos += len(packed)
    assert pos == N and pos - U == H
    print("two-centroid trees:", pos - U, "pooled:", pos, flush=True)
    rec.sort(kind="quicksort")

    equal_edges = []
    for lo in range(0, N - 1, 500000):
        hi = min(lo + 500000, N - 1)
        same = (rec[lo:hi] ^ rec[lo + 1:hi + 1]) < np.uint64(1 << 32)
        equal_edges.append(lo + np.flatnonzero(same))
    e = np.concatenate(equal_edges)
    assert len(e)
    breaks = np.r_[0, np.flatnonzero(np.diff(e) != 1) + 1, len(e)]
    sizes = np.diff(breaks) + 1
    starts = e[breaks[:-1]]
    offsets = np.cumsum(sizes) - sizes
    idx = np.arange(int(sizes.sum())) + np.repeat(starts - offsets, sizes)
    ids = (rec[idx] & np.uint64(0xffffffff)).astype(np.int64)
    del rec, idx, e, equal_edges

hist = Counter(map(int, sizes))
hist[1] = N - len(ids)
assert sum(k * v for k, v in hist.items()) == N
print("q=3 distinct residues:", sum(hist.values()),
      "bucket size -> count:", dict(sorted(hist.items())), flush=True)

order = np.argsort(ids)
sorted_ids = ids[order]
assert np.all(sorted_ids[1:] > sorted_ids[:-1])
v9 = np.empty(len(ids), dtype=np.int64)
filled = 0
for base, nr, s, gs in blocks:
    C = count[s]
    lo, hi = np.searchsorted(sorted_ids, [base, base + nr * C])
    for j in range(lo, hi, 4096):
        sl = slice(j, min(j + 4096, hi))
        rows, cols = np.divmod(sorted_ids[sl] - base, C)
        L, low = left_rows(9, s, gs, rows)
        assert np.all(cols >= low)
        v = np.einsum("ij,ij->i", L, data[9][3][s][cols])
        if s == 12:
            pv = data[9][2][first[12]:]
            v += pv[rows] * pv[cols]
        v9[order[sl]] = v % p
        filled += len(v)
assert filled == len(ids)

pairs = cross = 0
product = 1
survivors = []
for j in range(1, int(sizes.max())):
    start = offsets[sizes > j]
    for i in range(j):
        a, b = start + i, start + j
        d = v9[a] - v9[b]
        pairs += len(d)
        cross += int(np.count_nonzero((ids[a] >= joinbase) != (ids[b] >= joinbase)))
        for x in d.tolist():
            product = product * x % p
        for k in np.flatnonzero(d == 0):
            survivors.append((int(ids[a[k]]), int(ids[b[k]])))
assert pairs == sum(math.comb(k, 2) * v for k, v in hist.items())
print("q=3 tied unordered pairs:", pairs, "cross-centroid-class pairs:", cross)
print("q=9 squared-difference product mod p:", product**2 % p)
print("simultaneously tied pairs:", len(survivors), flush=True)

def rebuild(identifier):
    base, nr, s, gs = blocks[bisect_right(bases, identifier) - 1]
    row, col = divmod(identifier - base, count[s])
    if s == 12:
        return tuple(sorted(rooted(first[s] + row) + (rooted(first[s] + col),)))
    parts = [rooted(first[s] + col)]
    for t, m in reversed(gs):
        inds = choices(t, m)
        row, d = divmod(row, len(inds))
        parts.extend(rooted(first[t] + int(k)) for k in inds[d])
    assert row == 0
    return tuple(sorted(parts))

def edges_and_code(tree):
    adj, edges = [], []
    def visit(t):
        u = len(adj)
        adj.append([])
        for child in t:
            v = visit(child)
            edges.append((u, v))
            adj[u].append(v)
            adj[v].append(u)
        return u
    visit(tree)
    assert len(adj) == 24 and len(edges) == 23
    def code(u, parent):
        return "(" + "".join(sorted(code(v, u) for v in adj[u] if v != parent)) + ")"
    return sorted(edges), min(code(u, -1) for u in range(24))

for a, b in survivors:
    T, S = rebuild(a), rebuild(b)
    et, ct = edges_and_code(T)
    es, cs = edges_and_code(S)
    print("IDs:", a, b, "edges:", et, es, "canonical codes:", ct, cs, flush=True)
    assert ct != cs
    diff = Counter()
    for sign, tree in ((1, T), (-1, S)):
        for (u, rest), x in forests(tree).items():
            diff[tuple(sorted(rest + (u,)))] += sign * x
    D = [1] + [0] * 276
    for k in range(1, 25):
        for j in range(276, k - 1, -1):
            D[j] -= D[j - k]
    cert = [0] * 277
    for part, mult in diff.items():
        if mult:
            quot = D.copy()
            for k in part:
                for j in range(k, 277):
                    quot[j] += quot[j - k]
            cert = [x + mult * y for x, y in zip(cert, quot)]
    print("integer D24*(P_T-P_S), degrees 0..276:", cert)
    print("certified counterexample:", not any(cert), flush=True)
```
