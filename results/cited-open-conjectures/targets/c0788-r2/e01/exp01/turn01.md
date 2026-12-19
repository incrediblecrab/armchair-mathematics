```python
from itertools import product, combinations
from math import comb
import numpy as np

R = range(5)
G0 = np.array([(0, 0) + a for a in product(R, repeat=3) if sum(a) % 5], dtype=np.int64)
G1 = np.array(list(product(R, repeat=5)), dtype=np.int64)

def row_tables(graphs, j):
    # Fibre indices are (j,r): row 0 is intact; row 1 lacks (r,t)=(0,0).
    fibres = [(1, 2) if (j, r) == (1, 0) else (0, 1, 2) for r in R]
    local = [
        [[sum(sum(s) % 3 == u for s in combinations(f, k)) for u in range(3)]
         for k in range(len(f) + 1)]
        for f in fibres
    ]
    ks = (12, 9, 6, 3) if j == 0 else (3, 6, 9, 12)
    tables = {k: np.zeros((len(graphs), 25, 3), dtype=np.int64) for k in ks}
    idx = np.arange(len(graphs))
    sign = 1 if j == 0 else -1
    for c in product(*(range(len(f) + 1) for f in fibres)):
        k = sum(c)
        if k not in tables:
            continue
        w = [1, 0, 0]
        for r in R:
            v = local[r][c[r]]
            w = [sum(w[(u-h) % 3] * v[h] for h in range(3)) for u in range(3)]
        x = sign * sum(r * c[r] for r in R) % 5
        y = (sign * (graphs @ np.array(c))) % 5
        tables[k][idx, 5*x + y, :] += [w[(sign*u) % 3] for u in range(3)]
    for k, h in tables.items():
        assert np.all(h.sum(axis=(1, 2)) == comb(sum(map(len, fibres)), k))
    return [tables[k] for k in ks]

left, right = row_tables(G0, 0), row_tables(G1, 1)
total = np.zeros((len(G0), len(G1)), dtype=np.int64)
by_q = []
print("normalized graphs and pair count:", len(G0), len(G1), total.size)
for q, (a, b) in enumerate(zip(left, right), 1):
    # Row 1 residues have already been negated, including the t-sum.
    matches = (a.sum(axis=2) > 0).astype(np.int64) @ (b.sum(axis=2) > 0).astype(np.int64).T
    ways = a.reshape(len(a), 75) @ b.reshape(len(b), 75).T
    assert np.array_equal(matches > 0, ways > 0)
    total += ways
    by_q.append(ways)
    print("q, pairs with intersection, min/max common C5^2 residues, min/max lifted subsets:",
          q, np.count_nonzero(matches), (matches.min().item(), matches.max().item()),
          (ways.min().item(), ways.max().item()))

# q=0 would take all of row 0, whose C5 height sum is nonzero; q=5 exceeds row 1 capacity.
assert np.all((3 * G0.sum(axis=1)) % 5 != 0)
i, h = np.unravel_index(total.argmin(), total.shape)
a0, a1 = G0[i].tolist(), G1[h].tolist()
print("zero-free pairs:", np.count_nonzero(total == 0))
print("min/max number of 15-point zero sums:", total.min().item(), total.max().item())
print("minimizer a0, a1; counts by q:", a0, a1, [w[i,h].item() for w in by_q])

# Independent check of the minimizing pair, using distinct points directly in C15^2.
A = [((6*r + 10*t) % 15, (6*a[r] + 10*j) % 15)
     for j, a in enumerate((a0, a1)) for r in R for t in range(3)
     if (j, r, t) != (1, 0, 0)]
assert len(A) == len(set(A)) == 29
dp = np.zeros((16, 15, 15), dtype=np.int64)
dp[0, 0, 0] = 1
for x, y in A:
    dp[1:] += np.roll(dp[:-1], (x, y), axis=(1, 2))
assert dp[15].sum() == comb(29, 15) and dp[15, 0, 0] == total[i,h]
print("direct distinct-subset DP at minimizer:", dp[15, 0, 0].item())

sizes = []
for a in G0.tolist():
    S = {(0, 0)}
    for _ in range(7):
        S = {((x+r) % 5, (y+a[r]) % 5) for x, y in S for r in R}
    sizes.append(len(S))
print("normalized row-0 graphs with 7X=C5^2:", sizes.count(25), "of", len(sizes))
```
