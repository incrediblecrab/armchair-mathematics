```python
from math import comb, factorial
from collections import Counter

# Exact finite check of the same scaling window. For 257 <= n <= 320,
# 32 < 2*sqrt(n) < 36 and n^(1/6) < 8/3, so every target k is in [6,67].
N0, N1, lo, hi, depth = 257, 320, 6, 67, 16
K = hi + depth
M = N1 + K - 1
rows = {n: [0, 1] for n in range(N0, N1 + 1)}
fac = [factorial(i) for i in range(K + 2)]

# Coefficients scaled by (m!)^2. In the Toda numerator, pairing terms
# with indices i+j=m+1 gives the square (C(m,i)-C(m,i-1))^2.
den, num = [], []
for m in range(M):
    b = [comb(m, i) for i in range(m + 1)]
    den.append([z*z for z in b[1:]])
    num.append([(b[i]-b[i-1])**2 for i in range(1, m//2 + 1)])

prev = [1] + [0]*M  # D_0
cur = [1]*(M+1)     # D_1
for k in range(2, K+1):
    nxt = []
    for m in range(len(cur)-1):
        v = cur[m+1] + sum(w*cur[i]*cur[m+1-i]
                           for i, w in enumerate(num[m], 1))
        v -= sum(w*prev[i]*nxt[m-i] for i, w in enumerate(den[m], 1))
        nxt.append(v)
    assert nxt[:k+1] == fac[:k+1] and nxt[k+1] == fac[k+1]-1
    if k == 2:
        assert all(v == comb(2*m, m)//(m+1) for m, v in enumerate(nxt))
    for n, row in rows.items():
        row.append(nxt[n] - cur[n])
    prev, cur = cur, nxt

hist = Counter()
for n, row in rows.items():
    left = lo-depth
    a = [row[k] if k >= 0 else 0 for k in range(left, K+1)]
    trace = []
    for d in range(depth+1):
        assert min(a) >= 0, (n, d, left+a.index(min(a)), min(a))
        if d == depth:
            hist["direct to 16"] += 1
            break
        pairs = [(y*y, x*z) for x, y, z in zip(a, a[1:], a[2:])]
        if n in (257, 320):
            trace.append(min((10**6*A//B, left+i+1)
                             for i, (A, B) in enumerate(pairs) if B))
        # If A>=3B on this interior then (2/3)a_k^2 <= L(a)_k <= a_k^2.
        # Hence the ratio bound propagates on each successive interior.
        if all(A >= 3*B for A, B in pairs):
            hist[d] += 1
            break
        a = [A-B for A, B in pairs]
        left += 1
    if n in (257, 320):
        print("n", n, "(floor(10^6 min A/B), k) by depth:", trace)
print("first local certificate depths:", hist)
print("certified (n,k,r) triples:", len(rows)*(hi-lo+1)*depth)
```
