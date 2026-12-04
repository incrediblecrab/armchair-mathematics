```python
from collections import defaultdict
from math import isqrt
import numpy as np

Ns = (70, 77)

def hits(N, a, q):
    out = []
    for i in range(N):
        n = a + i*q
        if n >= 0:
            r = isqrt(n)
            if r*r == n:
                out.append((i, r))
    return out

bench = {N: len(hits(N, 1, 24)) for N in Ns}
assert bench == {70: 13, 77: 14}

# For k=d, W=d(u²+v²) identically and z=(u+v)/(u-v).
# The three roots, before removing a common factor, are x,y,Z below.
U, V = np.tril_indices(1000, -1)
U, V = U.astype(np.int64)+1, V.astype(np.int64)+1
keep = (np.gcd(U, V) == 1) & (2*U*V + V*V >= U*U)
U, V = U[keep], V[keep]
x, y, Z = 2*U*V + V*V-U*U, U*U+V*V, U*U+2*U*V-V*V
g = np.gcd(np.gcd(x, y), Z)
x, y, Z = x//g, y//g, Z//g
D = y*y-x*x
assert np.all((D > 0) & (Z*Z-y*y == D))
minscale = np.array([0] + [next(m for m in range(1, h+1) if m*m % h == 0)
                            for h in range(1, 7)], dtype=np.int64)
hist = {N: np.zeros(N+1, dtype=np.int64) for N in Ns}
ties = {N: defaultdict(set) for N in Ns}
best = {N: (-1, None) for N in Ns}
# |a+jq| <= 77*36*(2*1000²)², including before division by d.
assert 77*36*(2*1000**2)**2 < 2**62

for d in range(1, 7):
    m = minscale[d//np.gcd(D, d)]
    a, q = (m*x)**2, m*m*D//d
    assert np.all(a+d*q == (m*y)**2) and np.all(a+2*d*q == (m*Z)**2)
    L = 76-2*d
    js = np.arange(-L, 77, dtype=np.int64)
    for b in range(0, len(U), 512):
        sl = slice(b, b+512)
        vals = a[sl, None] + q[sl, None]*js
        pos = np.maximum(vals, 0)
        r = np.sqrt(pos).astype(np.int64)
        r -= (r*r > pos)
        sq = r*r
        # The integer brackets certify every floor root, independently of rounding.
        assert np.all((sq <= pos) & (pos < (r+1)*(r+1)))
        bits = (sq == vals)
        pref = np.zeros((len(vals), len(js)+1), dtype=np.int16)
        np.cumsum(bits, axis=1, dtype=np.int16, out=pref[:, 1:])
        for N in Ns:
            slack = N-1-2*d
            i0 = L-slack
            scores = pref[:, i0+N:L+N+1] - pref[:, i0:L+1]
            hist[N] += np.bincount(scores.ravel(), minlength=N+1)
            high = int(scores.max())
            if high > best[N][0]:
                row, col = map(int, np.unravel_index(scores.argmax(), scores.shape))
                i = b+row
                Q = int(q[i])
                A = int(a[i])+(col-slack)*Q
                cert = hits(N, A, Q)
                assert len(cert) == high
                best[N] = high, (N, A, Q, cert, (int(U[i]), int(V[i]), d, d))
                if high > bench[N]:
                    print("COUNTEREXAMPLE", best[N], flush=True)
            for row, col in zip(*np.nonzero(scores == bench[N])):
                i = b+int(row)
                Q = int(q[i])
                ties[N][Q].add(int(a[i])+(int(col)-slack)*Q)
    print("finished shared-root gap", d, flush=True)

print("admissible coprime increment pairs", len(U))
for N in Ns:
    total = int(hist[N].sum())
    assert total == len(U)*sum(N-2*d for d in range(1, 7))
    print("N", N, "shared configurations", 6*len(U), "window incidences", total,
          "by hits", [(i, int(n)) for i, n in enumerate(hist[N]) if n],
          "distinct tie starts by step", {q: sorted(A) for q, A in sorted(ties[N].items())},
          "best", best[N], flush=True)
```
