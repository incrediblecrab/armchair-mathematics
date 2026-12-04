```python
from collections import Counter
from itertools import combinations
from math import comb

# W = {0,...,8}, with path 0-1-...-6 and planted centers 7,8.
W = (1 << 9) - 1
chords = [(i, j) for i in range(7) for j in range(i + 2, 7)]
base = [(i, i + 1) for i in range(6)] + [(7, 8)]
base += [(i, a) for i in range(7) for a in (7, 8)]
INF = 1000

def row_bound(extra):
    adj = [0] * 9
    for i, j in base + list(extra):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    omega = [0] * (W + 1)
    for m in range(1, W + 1):
        bit = m & -m
        rest = m ^ bit
        omega[m] = max(omega[rest], 1 + omega[rest & adj[bit.bit_length() - 1]])

    best = [INF] * 4
    for row in range(W + 1):
        if omega[row] < 4:  # necessary for repairing xz
            continue
        size = row.bit_count()
        dz = max(0, 5 - size)
        for w in range(9):
            if not (row >> w) & 1:
                # A repair of zw needs a common K4 before addition.
                # Neither twin sees z. At most omega[row & adj[w]]
                # members of that clique can lie in W.
                dz = max(dz, 4 - omega[row & adj[w]])
        missing_centers = ((W ^ row) >> 7) & 3
        best[missing_centers] = min(best[missing_centers], 2 * (size - 4) + dz)

    # Repetition is allowed. Minimize over seven rows whose omitted
    # centers cover {7,8}; otherwise a planted center is universal.
    # A universal vertex costs at least 17 + sat(17,K3 join P7) = 75
    # by Proposition 2.4 and Theorem 1.2.
    dp = [0, INF, INF, INF]
    for _ in range(7):
        nd = [INF] * 4
        for a, va in enumerate(dp):
            for b, vb in enumerate(best):
                nd[a | b] = min(nd[a | b], va + vb)
        dp = nd
    return dp[3]

print("a7 =", 2**4 - 2, "sat(14,P7) =", 14 - 14//14,
      "benchmark =", comb(4, 2) + 4*14 + 14 - 14//14)
survivors = []
for c in range(4):
    hist = Counter()
    budget = 2 * (7 - c)  # 2h + sum_z d_Z(z) = 2h + 2l
    for extra in combinations(chords, c):
        lower = row_bound(extra)
        hist[lower] += 1
        if lower <= budget:
            survivors.append(extra)
    print("c =", c, "chord sets =", sum(hist.values()), "budget =", budget,
          "minimum row-cost histogram =",
          {("infeasible" if t == INF else t): hist[t] for t in sorted(hist)},
          "passing =", sum(v for t, v in hist.items() if t <= budget))
print("surviving chord sets:", len(survivors), survivors[:20])
```
