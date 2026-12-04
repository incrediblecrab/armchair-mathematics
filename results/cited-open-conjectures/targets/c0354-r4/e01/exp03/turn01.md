```python
from math import comb
import numpy as np

S = range(32)
bar = [31 ^ s for s in S]
upsets = [0, 1]
for k in range(5):
    upsets = [lo | (hi << (1 << k)) for lo in upsets for hi in upsets
              if lo & ~hi == 0]
assert len(upsets) == len(set(upsets)) == 7581

families, discounts, supports = [], [], []
for f in upsets:
    members = [s for s in S if (f >> s) & 1]
    if any((s & t).bit_count() < 2 for s in members for t in members):
        continue
    e = [-1 if s in members else int(any(s & t == 0 for t in members)) for s in S]
    assert e == [int(bar[s] in members) - int(s in members) for s in S]
    families.append(members)
    discounts.append(e)
    supports.append(sum(1 << k for k in range(5)
                        if any(e[s] != e[s ^ (1 << k)] for s in S)))
assert len(families) == 328
E = np.array(discounts, dtype=np.int64)
support = np.array(supports)
overlap = (support[:, None] & support[None, :]) != 0
ones = np.array([[(s & t).bit_count() for t in S] for s in S])
zeros = ones[np.ix_(bar, bar)]

def H(m, r):
    return sum(comb(m, i) for i in range(r, m + 1))

def K(m, t):
    d = m - (m - t) % 2
    return (1 << (m - d)) * H(d, (d + t) // 2)

def generators(index):
    members = families[index]
    return [tuple(k + 1 for k in range(5) if s & (1 << k))
            for s in members if not any(t != s and t & s == t for t in members)]

for n, p, q in [(35, 2, 6), (39, 3, 7)]:
    products = {m: K(m, p) * K(n - m, q) for m in range(p, n - q + 1)}
    M = max(products.values())
    print("case", (n, p, q), "M", M, "optimal product block sizes",
          [(m, n - m) for m, v in products.items() if v == M])
    best, tested, tied, above = {}, 0, 0, 0
    print("a b | maximum | best with shared dependence | ties with M | above M")
    for a in range(p + 2, n - 5 - (q + 2) + 1, 2):
        b = n - 5 - a
        assert (b - q) % 2 == 0
        A = (a + p) // 2 + E
        B = (b + q) // 2 + E[:, bar]

        # Each trace-pair inequality depends on just one of the two up-sets.
        cx = ones + np.maximum(0, A[:, :, None] + A[:, None, :] - a)
        cy = zeros + np.maximum(0, B[:, :, None] + B[:, None, :] - b)
        assert cx.min() >= p and cy.min() >= q

        X = np.array([H(a, r) for r in range(a + 1)], dtype=np.int64)[A]
        Y = np.array([H(b, r) for r in range(b + 1)], dtype=np.int64)[B]
        sizes = X @ Y.T  # Nonnegative sums bounded by 2**n, so int64 is exact.
        nt, na = int((sizes == M).sum()), int((sizes > M).sum())
        tested += sizes.size
        tied += nt
        above += na
        print(a, b, int(sizes.max()), int(sizes[overlap].max()), nt, na)
        for label, scores in [("all", sizes), ("shared", np.where(overlap, sizes, -1))]:
            i, j = map(int, np.unravel_index(scores.argmax(), scores.shape))
            v = int(scores[i, j])
            if label not in best or v > best[label][0]:
                direct = sum(H(a, int(A[i, s])) * H(b, int(B[j, s])) for s in S)
                assert direct == v
                best[label] = (v, a, b, generators(i), generators(j),
                               int(cx[i].min()), int(cy[j].min()))
    print("tested, tied, above:", tested, tied, above)
    for label, (v, a, b, L, J, x, y) in best.items():
        print(label, "size", v, "size-M", v - M, "split", (a, 5, b),
              "minimal L", L, "minimal J", J, "trace minima", (x, y))
```
