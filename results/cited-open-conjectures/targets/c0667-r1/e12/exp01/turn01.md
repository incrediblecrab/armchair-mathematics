```python
from functools import lru_cache

def ranked_floor(edges2, j, B):
    # For x=a/B>0, the omitted leaf-difference eigenvalues are all zero.
    weights = tuple(w * B * B for w in edges2)
    def above(a):
        prev, cur = 1, a
        sign, changes = 1, 0
        for w in weights:
            prev, cur = cur, a * cur - w * prev
            if cur:
                new = 1 if cur > 0 else -1
                changes += new != sign
                sign = new
        return changes
    lo, hi = 0, 9 * B
    assert above(hi) == 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if above(mid) >= j:
            lo = mid
        else:
            hi = mid
    return lo  # lo < B*lambda_j <= lo+1

previous = None
for n in range(61, 90):
    bits = 104 if n <= 66 else 128
    B = 1 << bits
    rows = []
    for k in range((n - 2) // 2 + 1):
        ell = n - 2*k
        edges = (1,) * (ell-1)
        if k:
            edges = (k,) + edges + (k,)
        a, b = (ranked_floor(edges, j, B) for j in (1, 2))
        rows.append((a-b-1, k, b))
    rows.sort()
    L, k, b = rows[0]
    L2, k2, _ = rows[1]
    assert L+2 < L2
    print(f"n={n} B=2^{bits} k={k} b={b} L={L} other_lower={L2} runner_k={k2}", flush=True)
    if n > 67 and k != previous:
        break
    previous = k
```

