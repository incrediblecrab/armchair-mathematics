```python
from math import comb, factorial
from fractions import Fraction
import numpy as np

N, J = 72, 11
TIE = 1 << J
layers = [np.array([0], dtype=np.uint16)] + [
    np.empty(0, dtype=np.uint16) for _ in range(N)
]

# One entry per partition, ordered lexicographically by (m_J,...,m_1),
# where m_d is the multiplicity of row length d. Retain the presence
# bits and whether the largest part occurs at least twice.
for d in range(1, J + 1):
    bit = 1 << (d - 1)
    new = []
    for n in range(N + 1):
        blocks = [layers[n]]
        for m in range(1, n // d + 1):
            lower = layers[n - m*d] & (bit - 1)
            blocks.append(lower | bit | (TIE if m >= 2 else 0))
        new.append(np.concatenate(blocks))
    layers = new
del new, blocks

width = np.array([(s & (TIE - 1)).bit_length() for s in range(2*TIE)],
                 dtype=np.uint8)
records = {}
prev = np.array([1], dtype=object)
for n in range(1, N + 1):
    old, cur = layers[n-1], layers[n]
    f = np.zeros(len(cur), dtype=object)  # arbitrary-precision Python integers
    f[(cur & 1) != 0] = prev
    for d in range(2, min(n, J) + 1):
        bit = 1 << (d - 1)
        # Removing a d-corner translates the multiplicity vector by
        # -e_d+e_(d-1), preserving lex order. Its image is exactly the
        # predecessor shapes with a row of length d-1.
        f[(cur & bit) != 0] += prev[(old & (bit >> 1)) != 0]
    prev = f

    A, B = [0]*(J+1), [0]*(J+1)
    labels = width[cur] + (J+1)*((cur & TIE) != 0)
    for j in range(1, min(n, J) + 1):
        for bins, label in ((A, j+J+1), (B, j)):
            v = f[labels == label]
            if v.size:
                bins[j] = int(v @ v)
    P = [a+b for a,b in zip(A,B)]
    assert P[1] == 1 and sum(P[:3]) == comb(2*n, n)//(n+1)
    if n <= J:
        assert sum(P) == factorial(n)

    if n < 51:
        continue
    for k in range(1, J):
        if not 9*n <= 16*k*k <= 25*n:
            continue
        a, b, p = (v[k-1:k+2] for v in (A, B, P))
        ga, gb, D = (v[1]**2 - v[0]*v[2] for v in (a, b, p))
        X = 2*a[1]*b[1] - a[0]*b[2] - b[0]*a[2]
        W = ga + gb
        assert D == W + X
        records[n,k] = dict(a=a, b=b, p=p, ga=ga, gb=gb, W=W, X=X, D=D)

print("Tested pairs:", len(records))
for field in ("ga", "gb", "W", "X", "D"):
    vals = [r[field] for r in records.values()]
    print(field, "negative/zero/positive:", sum(v<0 for v in vals),
          vals.count(0), sum(v>0 for v in vals))

scale = 10**12
details = set()
metrics = {
    "D/P_k^2": {i: Fraction(r["D"], r["p"][1]**2) for i,r in records.items()},
    "-X/W (W>0)": {i: Fraction(-r["X"], r["W"]) for i,r in records.items()
                   if r["W"] > 0},
}
for name, metric in metrics.items():
    if not metric:
        continue
    for tag, fn in (("min", min), ("max", max)):
        i = fn(metric, key=metric.get)
        print(name, tag, i, "floor(10^12 * value) =", (scale*metric[i])//1)
        if (name, tag) in (("D/P_k^2", "min"), ("-X/W (W>0)", "max")):
            details.add(i)

decreasing = sum(
    a[0]*p[1] > a[1]*p[0] and a[1]*p[2] > a[2]*p[1]
    for r in records.values() for a,p in [(r["a"], r["p"])]
)
print("Tied fraction strictly decreases across both neighbors:", decreasing)
bad = [i for i,r in records.items() if r["D"] < 0]
if bad:
    details.add(bad[0])
for i in sorted(details):
    r = records[i]
    print("Exact case", i)
    for field in ("a", "b", "p", "W", "X", "D"):
        print(field, r[field])
```
