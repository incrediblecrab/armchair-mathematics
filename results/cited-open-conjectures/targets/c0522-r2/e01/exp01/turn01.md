```python
from math import comb
import numpy as np

print("k h delta residuals unmatched B critical/edges C witnesses(a0a1,a0b0)")
for k in range(2, 6):
    m = 2*k
    n = 2*m
    full = (1 << n) - 1
    S = np.fromiter((s for s in range(full + 1) if s.bit_count() == m),
                    dtype=np.int32, count=comb(n, m))
    for h in range(2, m + 1):
        edges = [(u, v) for v in range(n) for u in range(v)
                 if u//m == v//m or (v-m-u) % m < h]

        # Count perfect matchings by choosing the partner of the largest vertex.
        pm = np.zeros(full + 1, dtype=np.int64)
        pm[0] = 1
        for u, v in edges:  # grouped by increasing v
            t, b = 1 << u, 1 << v
            pm[b:2*b].reshape(-1, 2*t)[:, t:] += pm[:b].reshape(-1, 2*t)[:, :t]

        inside = pm[S] > 0
        outside = pm[full ^ S] > 0
        B = int(np.any(outside & ~inside))
        eligible = S[inside & outside]
        witnesses = {}
        for u, v in edges:
            endpoints = (1 << u) | (1 << v)
            T = eligible[(eligible & endpoints) == endpoints]
            # Exactly pm[T ^ endpoints] perfect matchings of T use this edge.
            witnesses[u, v] = int(np.count_nonzero(pm[T] == pm[T ^ endpoints]))
        critical = sum(w > 0 for w in witnesses.values())
        print(k, h, m-1+h, len(S), int(np.count_nonzero(~inside)), B,
              f"{critical}/{len(edges)}", int(critical == len(edges)),
              (witnesses[0, 1], witnesses[0, m]), flush=True)
```
