```python
from itertools import combinations, permutations
from math import comb, gcd
import numpy as np

def family(n):
    cuts = list(combinations(range(1, n), 2))
    orders = list(permutations(range(3)))
    raw = []
    for a, b in cuts:
        pieces = (tuple(range(a)), tuple(range(a, b)), tuple(range(b, n)))
        for order in orders:
            for mask in range(8):
                raw.append(sum((pieces[t][::-1] if mask & (1 << t) else pieces[t]
                                for t in order), ()))
    raw = np.array(raw, dtype=np.int16)
    # Translation or negation of progression indices induces the same
    # operation on labels after multiplication by any step d.
    key = (raw - raw[:, :1]) % n
    key = np.where(2 * key[:, 1:2] > n, (-key) % n, key)
    _, reps, weights = np.unique(key, axis=0, return_index=True, return_counts=True)
    return raw[reps], reps, weights, cuts, orders

def max_left_edges(p):
    batch, n = p.shape
    row = np.zeros((batch, n), dtype=np.uint8)
    col = row.copy()
    best = np.zeros(batch, dtype=np.uint8)
    for gap in range(1, n):
        blue = np.abs(p[:, gap:] - p[:, :-gap]) % 3 != 1
        # The previous diagonal supplies all strictly interior children.
        rmax = col[:, 1:]
        lmax = row[:, :-1]
        left = (rmax + 1) * blue
        right = (lmax + 1) * blue
        best = np.maximum(best, left.max(axis=1))
        row = np.maximum(lmax, left)
        col = np.maximum(rmax, right)
    return best

def certificate(p):
    # Count copies by vertex count using explicit sums over every next
    # position, independently of the running-max implementation.
    n = len(p)
    red = lambda i, j: abs(p[i] - p[j]) % 3 == 1
    triangles = sum(red(i, j) and red(j, k) and red(i, k)
                    for i, j, k in combinations(range(n), 3))
    blue = [[int(i < j and not red(i, j)) for j in range(n)] for i in range(n)]
    L = R = blue
    counts = {2: sum(map(sum, L))}
    for t in range(3, n + 1):
        A = [[0] * n for _ in range(n)]
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + t - 1, n):
                if blue[i][j]:
                    A[i][j] = sum(R[h][j] for h in range(i + 1, j))
                    B[i][j] = sum(L[i][i + 1:j])
        L, R = A, B
        counts[t] = sum(map(sum, L))
    return triangles, counts

for ell, n in [(9, 20), (10, 23), (15, 35)]:
    q, reps, weights, cuts, orders = family(n)
    hist = [0] * n
    best = n
    step_min = {}
    for d in range(1, n // 2 + 1):
        if gcd(d, n) != 1:
            continue
        p = (d * q) % n
        scores = np.concatenate([max_left_edges(p[s:s + 512])
                                 for s in range(0, len(p), 512)])
        for score in np.unique(scores):
            # d and n-d give identical colours at every ordered pair.
            hist[int(score)] += 2 * int(weights[scores == score].sum())
        u = int(scores.argmin())
        step_min[d] = int(scores[u])
        if step_min[d] < best:
            best = step_min[d]
            winner = p[u].tolist()
            cut_id, variant = divmod(int(reps[u]), 48)
            order_id, mask = divmod(variant, 8)
            params = (d, cuts[cut_id], orders[order_id], mask)
    assert sum(hist) == 48 * comb(n - 1, 2) * sum(gcd(d, n) == 1 for d in range(1, n))
    triangles, counts = certificate(winner)
    assert sorted(winner) == list(range(n)) and triangles == 0
    assert max(t for t, count in counts.items() if count) == best + 1
    assert best + 1 >= (n + 1) // 3
    print("ell,N:", ell, n, "parameter choices:", sum(hist),
          "avoiding choices:", sum(hist[:ell - 1]))
    print("step-pair minima (edges):", step_min)
    print("minimum max L:", best, "longest AP vertices:", best + 1,
          "minimizing choices:", hist[best])
    print("d,cuts,block order,reversal mask:", params, "label order:", winner)
    print("red triangles:", triangles, "blue AP counts at maximum, maximum+1, target:",
          [(t, counts[t]) for t in (best + 1, best + 2, ell)], flush=True)
```
