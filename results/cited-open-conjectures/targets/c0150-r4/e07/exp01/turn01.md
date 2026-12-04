```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, prod
import numpy as np

p, N = 998244353, 14_828_074
U = np.uint64
P = U(p)
children, size, end = [], [], [0]

def forests(weight, cap):
    """Nonincreasing branch IDs, each strictly below cap."""
    if weight == 0:
        yield ()
        return
    for i in range(min(cap, end[min(weight, len(end) - 1)])):
        for tail in forests(weight - size[i], i + 1):
            yield (i,) + tail

for k in range(1, 12):
    group = list(forests(k - 1, end[-1]))
    children.extend(group)
    size.extend([k] * len(group))
    end.append(len(children))
counts = np.diff(end).tolist()
assert counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]
print("Rooted branch counts:", counts, flush=True)

class Point:
    def __init__(self, q):
        den = [(1 - pow(q, j, p)) % p for j in range(1, 24)]
        assert all(den)
        print(f"D_23({q}) mod p = {prod(den) % p}", flush=True)
        h = np.array([0] + [pow(x, -1, p) for x in den], dtype=U)
        self.branch = []

        @lru_cache(maxsize=8192)
        def forest(t):
            if not t:
                return np.ones(1, dtype=U)
            # At most 12 products per coefficient; no uint64 overflow.
            return np.convolve(self.branch[t[0]], forest(t[1:])) % P
        self.forest = forest

        for t in children:
            r = forest(t)  # F_U(z) = z*r(z)
            v = (r @ h[1:len(r) + 1]) % P
            self.branch.append(np.concatenate(([v], (P - r) % P)))
        self.dual = {}
        for k in range(1, 12):
            b = np.stack(self.branch[end[k - 1]:end[k]])
            ix = 1 + np.arange(k + 1)[:, None] + np.arange(23 - k)
            # dual[B,i] = L(z^(1+i) * (P_B - F_B(z))).
            self.dual[k] = (b @ h[ix]) % P

a, b = Point(3), Point(9)
assert 16 * (p - 1)**2 < 2**64
records = np.empty(N, dtype=U)
catalog = []
pos = 0

for k in range(1, 12):
    rest = list(forests(22 - k, end[k]))
    base = len(catalog)
    catalog.extend((k, t) for t in rest)
    assert len(catalog) * 2048 <= 2**32
    cols = np.arange(counts[k - 1], dtype=U)
    dual = np.ascontiguousarray(a.dual[k].T)
    for s in range(0, len(rest), 128):
        batch = rest[s:s + 128]
        r = np.stack([a.forest(t) for t in batch])
        values = (r[:, :16] @ dual[:16]) % P
        if r.shape[1] > 16:
            values = (values + (r[:, 16:] @ dual[16:]) % P) % P
        # The distinguished largest branch must also have the largest ID.
        lower = np.array([max(0, t[0] - end[k - 1]) for t in batch], dtype=U)
        row = np.arange(base + s, base + s + len(batch), dtype=U)[:, None]
        ids = row * U(2048) + cols
        packed = ((values << U(32)) | ids)[cols >= lower[:, None]]
        records[pos:pos + len(packed)] = packed
        pos += len(packed)
assert pos == N
print("Canonical centroid multisets:", pos, flush=True)
records.sort()

# Consecutive equalities in the sorted residues delimit each nonsingleton bucket.
adj = []
for s in range(0, N - 1, 262144):
    e = min(s + 262144, N - 1)
    eq = (records[s:e] >> U(32)) == (records[s + 1:e + 1] >> U(32))
    adj.append(s + np.flatnonzero(eq))
adj = np.concatenate(adj)
if len(adj):
    cuts = np.r_[0, 1 + np.flatnonzero(np.diff(adj) != 1), len(adj)]
    starts, mult = adj[cuts[:-1]], np.diff(cuts) + 1
else:
    starts = mult = np.empty(0, dtype=np.int64)
hist = Counter(map(int, mult))
hist[1] = N - int(mult.sum())
print("q=3 bucket multiplicity -> count:", dict(sorted(hist.items())))
print("Distinct q=3 residues:", sum(hist.values()), flush=True)

def at9(code):
    row, col = divmod(code, 2048)
    k, t = catalog[row]
    x, y = b.forest(t), b.dual[k][col]
    return sum(int(x[i:i + 16] @ y[i:i + 16])
               for i in range(0, len(x), 16)) % p

pairs, product9, survivors = 0, 1, []
for s, m in zip(starts, mult):
    ids = [int(v) & 0xffffffff for v in records[s:s + m]]
    for (i, u), (j, v) in combinations([(i, at9(i)) for i in ids], 2):
        pairs += 1
        product9 = product9 * (u - v)**2 % p
        if u == v:
            survivors.append((i, j))
assert pairs == sum(comb(m, 2) * n for m, n in hist.items())
assert (product9 != 0) == (not survivors)
print("Unordered q=3 tied pairs:", pairs)
print("Product of squared q=9 differences mod p:", product9)
print("Pairs tied at both points:", len(survivors), flush=True)

def centroid_branches(code):
    row, col = divmod(code, 2048)
    k, t = catalog[row]
    return (end[k - 1] + col,) + t

def edges(t):
    result = []
    def visit(parent, branches):
        for i in branches:
            v = len(result) + 1
            result.append((parent, v))
            visit(v, children[i])
    visit(0, t)
    assert len(result) == 22
    return result

if survivors:
    K = 23 * 22 // 2
    # Pack exact coefficients through degree K as base-2^bits digits.
    # Even unrestricted colorings of any weight <= K on <= 23 vertices
    # have each coefficient bounded by this weak-composition count.
    bits = comb(K + 22, 22).bit_length()
    digit = (1 << bits) - 1
    mask = (1 << (bits * (K + 1))) - 1

    @lru_cache(None)
    def color(t):
        sub = [color(children[i]) for i in t]
        fixed = []
        for c in range(K + 1):
            value = 1 << (bits * c)
            for total, child_fixed in sub:
                value = (value * (total - child_fixed[c])) & mask
            fixed.append(value)
        return sum(fixed) & mask, fixed

    for i, j in survivors:
        t, u = centroid_branches(i), centroid_branches(j)
        print("IDs:", i, j, "edge lists:", edges(t), edges(u), flush=True)
        x, y = color(t)[0], color(u)[0]
        coeff = [((x >> (bits*d)) & digit) - ((y >> (bits*d)) & digit)
                 for d in range(K + 1)]
        for h in range(1, 24):
            for d in range(K, h - 1, -1):
                coeff[d] -= coeff[d - h]
        # D_23 clears every forest term, with quotient degree <= K.
        exact = {d: v for d, v in enumerate(coeff) if v}
        assert all(sum(v * pow(q, d, p) for d, v in exact.items()) % p == 0
                   for q in (3, 9))
        print("Integer D_23*(P_T-P_T') nonzero coefficients:", exact)
        print("Certified counterexample:", not exact, flush=True)
```
