```python
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import combinations, groupby
from math import comb, prod
import numpy as np

M = (3, 998244353)
N = (7, 167772161)
expected = 14_828_074

# Branch IDs increase by size. Forests are nonincreasing tuples of IDs,
# stored in blocks of increasing largest ID.
children, size = [], []
forests, heads, tails = [[()]], [[-1]], [[0]]
for s in range(1, 15):
    if s <= 11:
        children.extend(forests[s - 1])
        size.extend([s] * len(forests[s - 1]))
    fs, hs, ts = [], [], []
    for j, k in enumerate(size):
        r = s - k
        m = bisect_right(heads[r], j)
        fs.extend((j,) + h for h in forests[r][:m])
        hs.extend([j] * m)
        ts.extend(range(m))
    forests.append(fs)
    heads.append(hs)
    tails.append(ts)

assert [size.count(k) for k in range(1, 12)] == [
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842
]

# Each block fixes the shortest prefix A of weight at least 8.
# The possible suffixes B are an initial segment of forests[22-a].
blocks, offsets = [], []
total = 0
for a in range(8, 15):
    for i, h in enumerate(forests[a]):
        if a - size[h[-1]] >= 8:
            continue
        m = bisect_right(heads[22 - a], h[-1])
        if m:
            offsets.append(total)
            blocks.append((a, i, m))
            total += m
assert total == expected, total
print("canonical centroid multisets:", total, flush=True)

def tables(q, p):
    # Every unreduced dot product or convolution coefficient below
    # sums at most 15 products of canonical field representatives.
    assert 15 * (p - 1)**2 < 2**64
    mod = np.uint64(p)
    L = np.array([0] + [pow(1 - pow(q, k, p), -1, p)
                        for k in range(1, 24)], dtype=np.uint64)
    P = [np.ones((1, 1), dtype=np.uint64)]
    factors = []
    for s in range(1, 15):
        if s <= 11:
            # F = z P_children; store L(F)-F.
            f = np.empty((len(P[s - 1]), s + 1), dtype=np.uint64)
            f[:, 0] = (P[s - 1] @ L[1:s + 1]) % mod
            f[:, 1:] = (mod - P[s - 1]) % mod
            factors.extend(f)
        row = np.empty((len(forests[s]), s + 1), dtype=np.uint64)
        for i, (j, t) in enumerate(zip(heads[s], tails[s])):
            row[i] = np.convolve(factors[j], P[s - size[j]][t]) % mod
        P.append(row)
    Q = {}
    for b in range(8, 15):
        hankel = L[1 + np.arange(b + 1)[:, None] + np.arange(23 - b)]
        Q[b] = (P[b] @ hankel) % mod

    # Independent edge-inclusion-exclusion evaluations on the star and path.
    star = sum((-1)**k * comb(22, k) * int(L[k + 1]) *
               pow(int(L[1]), 22 - k, p) for k in range(23)) % p
    si = forests[8].index((0,) * 8)
    sj = forests[14].index((0,) * 14)
    assert int(P[8][si] @ Q[14][sj]) % p == star
    path = [1]
    for s in range(1, 24):
        path.append(sum((-1)**(k - 1) * int(L[k]) * path[s - k]
                        for k in range(1, s + 1)) % p)
    chain = 0
    for _ in range(10):
        chain = children.index((chain,))
    j = forests[11].index((chain,))
    assert int(P[11][j] @ Q[11][j]) % p == path[23]
    return P, Q

P, Q = tables(*M)
keys = np.empty(total, dtype=np.uint64)
for start, (a, i, m) in zip(offsets, blocks):
    v = (Q[22 - a][:m] @ P[a][i]) % np.uint64(M[1])
    keys[start:start + m] = ((v << np.uint64(32)) |
                             np.arange(start, start + m, dtype=np.uint64))
del P, Q
keys.sort()
hi = keys.view(np.uint32).reshape(-1, 2)[:, int(np.little_endian)]
eq = hi[1:] == hi[:-1]
mask = np.zeros(total, dtype=bool)
mask[:-1] |= eq
mask[1:] |= eq
tied = keys[mask]
print("distinct first residues:", total - int(eq.sum()), flush=True)
del hi, eq, mask, keys

def location(tree_id):
    k = bisect_right(offsets, tree_id) - 1
    a, i, m = blocks[k]
    j = tree_id - offsets[k]
    assert 0 <= j < m
    return a, i, j

P, Q = tables(*N)
p = N[1]
hist = Counter()
pairs, product = 0, 1
survivors = []
for first, group in groupby(map(int, tied), key=lambda x: x >> 32):
    vals = []
    for key in group:
        tree_id = key & 0xffffffff
        a, i, j = location(tree_id)
        second = int(P[a][i] @ Q[22 - a][j]) % p
        vals.append((tree_id, second))
    hist[len(vals)] += 1
    for (u, x), (v, y) in combinations(vals, 2):
        pairs += 1
        product = product * (x - y)**2 % p
        if x == y:
            survivors.append((u, v, first, x))
print("first-pass nonsingleton bucket sizes -> counts:", sorted(hist.items()))
print("first-pass tied unordered pairs:", pairs)
print("product of squared second-pass differences mod", p, "=", product)
print("two-pass surviving pairs:", len(survivors), flush=True)

if survivors:
    def centroid(tree_id):
        a, i, j = location(tree_id)
        return forests[a][i] + forests[22 - a][j]

    @cache
    def profile(h):
        # Key: size of the root component, sorted sizes of closed components.
        d = {(1, ()): 1}
        for branch in h:
            nxt = Counter()
            for (r, lam), x in d.items():
                for (s, mu), y in profile(children[branch]).items():
                    rest = lam + mu
                    nxt[r, tuple(sorted(rest + (s,)))] += x * y
                    nxt[r + s, tuple(sorted(rest))] -= x * y
            d = {k: v for k, v in nxt.items() if v}
        return d

    D = [1] + [0] * 276
    for k in range(1, 24):
        for i in range(276, k - 1, -1):
            D[i] -= D[i - k]

    @cache
    def numerator(h):
        types = Counter()
        for (r, lam), x in profile(h).items():
            types[tuple(sorted(lam + (r,)))] += x
        out = [0] * 254
        for lam, x in types.items():
            if not x:
                continue
            g = D.copy()
            for k in lam:
                for i in range(k, 277):
                    g[i] += g[i - k]
            assert not any(g[254:])
            for i in range(254):
                out[i] += x * g[i]
        return tuple(out)

    def describe(h):
        edges = []
        def visit(branches, root):
            codes = []
            for b in branches:
                w = len(edges) + 1
                edges.append((root, w))
                codes.append(visit(children[b], w))
            return "(" + "".join(sorted(codes)) + ")"
        return visit(h, 0), edges

    exact_matches = 0
    for u, v, first, second in survivors:
        h, g = centroid(u), centroid(v)
        U, V = numerator(h), numerator(g)
        for (q, prime), value in ((M, first), (N, second)):
            den = prod(1 - pow(q, k, prime) for k in range(1, 24)) % prime
            for poly in (U, V):
                assert sum(c * pow(q, i, prime) for i, c in enumerate(poly)) % prime == den * value % prime
        bad = next((i for i in range(254) if U[i] != V[i]), None)
        if bad is not None:
            print("integer mismatch:", u, v, "degree", bad, U[bad], V[bad])
        else:
            c1, e1 = describe(h)
            c2, e2 = describe(g)
            assert c1 != c2 and len(e1) == len(e2) == 22
            exact_matches += 1
            print("COUNTEREXAMPLE:", c1, e1, c2, e2)
            print("common D23*S coefficients, degrees 0..253:", U)
    print("exact collisions:", exact_matches)
```
