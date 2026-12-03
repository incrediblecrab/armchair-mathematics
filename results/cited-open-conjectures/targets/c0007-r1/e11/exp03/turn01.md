```python
import numpy as np
from functools import lru_cache
from itertools import combinations

N = 84
ns = np.arange(N + 1, dtype=np.int16)
NEG = np.int8(-100)

def decode(code, p):
    digits = [(code // 6**r) % 6 for r in range(p)]
    return [1 + d % 3 for d in digits], [5 + d // 3 for d in digits]

def certify(p, n, code, expected):
    s, L = decode(code, p)
    E = {(i, j) for i in range(n) for j in range(i + 1, n)
         if j - i == s[i % p] or j - i == L[j % p]}
    ap4 = sum((a, d) in E and (b, d) in E and (b, c) in E
              for a, b, c, d in combinations(range(n), 4))
    adj = [0] * n
    for i, j in E:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    # Evaluate the independence polynomial at 2**(n+1).
    # All coefficients are at most 2**n, so no digit carries.
    @lru_cache(None)
    def poly(V):
        if not V:
            return 1
        v = V.bit_length() - 1
        W = V ^ (1 << v)
        return poly(W) + (poly(W & ~adj[v]) << (n + 1))

    z = poly((1 << n) - 1)
    alpha = (z.bit_length() - 1) // (n + 1)
    assert alpha == expected and ap4 == 0
    k = alpha + 1
    print(dict(p=p, n=n, short=s, incoming_long=L, zero_based=True,
               blue_edges=len(E), blue_AP4=ap4, alpha=alpha,
               maximum_independent_sets=z >> ((n + 1) * alpha),
               k=k, F=(7 * k + 1) // 2 - 3, score=2*n - 7*alpha),
          flush=True)

for p in (6, 7):
    mins = np.full(N + 1, 100, dtype=np.int16)
    witness = np.zeros(N + 1, dtype=np.int32)
    positives = np.zeros(N + 1, dtype=np.int64)
    zeros = np.zeros(N + 1, dtype=np.int64)
    positive_rules = 0
    masks = np.arange(32, dtype=np.uint8)[:, None]

    for start in range(0, 6**p, 1024):
        codes = np.arange(start, min(start + 1024, 6**p), dtype=np.int32)
        digits = np.array([(codes // 6**r) % 6 for r in range(p)], dtype=np.uint8)
        s, L = 1 + digits % 3, 5 + digits // 3
        lowcap, highcap = [], []
        for r in range(p):
            incoming = np.left_shift(np.uint8(1), L[r] - 1)
            for d in (1, 2, 3):
                incoming |= ((s[(r-d) % p] == d).astype(np.uint8) << (d-1))
            lowcap.append(np.where((masks & incoming) != 0, NEG, 100).astype(np.int8))
            highcap.append(np.where((incoming & 32) != 0, NEG, 100).astype(np.int8))

        # State bit d-1 records selection of vertex j-d before inserting j.
        # Nonexistent vertices start unselected; no other boundary adjustment is needed.
        dp = np.full((64, len(codes)), NEG, dtype=np.int8)
        dp[0] = 0
        nxt = np.empty_like(dp)
        work = np.empty_like(dp[:32])
        opt = np.zeros((N + 1, len(codes)), dtype=np.int8)
        for j in range(N):
            r = j % p
            skip, take = nxt[::2], nxt[1::2]
            np.maximum(dp[:32], dp[32:], out=skip)
            np.minimum(dp[32:], highcap[r], out=work)
            np.maximum(dp[:32], work, out=take)
            np.add(take, take >= 0, out=take)
            np.minimum(take, lowcap[r], out=take)
            dp, nxt = nxt, dp
            opt[j + 1] = dp.max(axis=0)

        idx = opt.argmin(axis=1)
        batch_min = opt[ns, idx]
        better = batch_min < mins
        mins[better] = batch_min[better]
        witness[better] = codes[idx[better]]
        scores = 2*ns[:, None] - 7*opt.astype(np.int16)
        positives += (scores > 0).sum(axis=1)
        zeros += (scores == 0).sum(axis=1)
        positive_rules += int((scores[1:] > 0).any(axis=0).sum())

    best = 2*ns - 7*mins
    peak = int(best[15:].max())
    peak_ns = [int(n) for n in ns[15:] if best[n] == peak]
    print(dict(p=p, rules=6**p, tested_nonempty_prefixes=84*6**p,
               positive_rule_prefix_pairs=int(positives[1:].sum()),
               rules_with_positive_prefix=positive_rules,
               peak_score_15_to_84=peak, peak_lengths=peak_ns,
               zero_score_pairs_15_to_84=int(zeros[15:].sum()),
               min_alpha_at_selected_lengths={n: int(mins[n])
                   for n in (15, 21, 28, 42, 56, 70, 84)}), flush=True)
    successes = np.flatnonzero(positives)
    for n in sorted({int(successes[0]) if successes.size else peak_ns[0], 84}):
        certify(p, n, int(witness[n]), int(mins[n]))
```
