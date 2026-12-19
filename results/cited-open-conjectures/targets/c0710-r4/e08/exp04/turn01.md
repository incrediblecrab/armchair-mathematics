```python
from math import isqrt

R = {q: tuple(r for r in range(1, q + 1) if r*r % q == 1) for q in (24, 120)}

def count(q, N):
    Y = isqrt(1 + q*(N - 1))
    return sum((Y + q - r)//q for r in R[q])

# Verify from the full residue lists that roots repeat in blocks of four.
step = {24: 12, 120: 30}
for q, s in step.items():
    assert R[q] == tuple(t + r for t in range(0, q, s) for r in R[q][:4])
    print("q, root step, first four roots:", q, s, R[q][:4])

def first(q, m):
    """First length at which 1 + q*i has m square hits."""
    k, j = divmod(m - 1, 4)
    r = step[q]*k + R[q][j]
    return 1 + (r*r - 1)//q

def certificate(f, k):
    a, b, c = (f(k + t) for t in range(3))
    return a, b - a, c - 2*b + a

ties = []
for j in range(1, 5):
    # Both differences are exactly quadratic in k: each root is affine in k,
    # and the divisions in first() are exact before adding 1.
    D = lambda k: first(120, 4*k+j) - first(24, 4*k+j)
    E = lambda k: first(120, 4*k+j) - first(24, 4*k+j+1)
    d, e = certificate(D, 0), certificate(E, 4)
    print("j, Newton coefficients for D(k) and E(4+k):", j, d, e)
    # (a,b,c) represents a + b*k + c*k*(k-1)/2 for every k >= 0.
    assert min(d) >= 0  # The m-th control hit never precedes the m-th benchmark hit.
    assert min(e) >= 0  # For k >= 4, even the next benchmark hit is no later.
    for k in range(4):
        m = 4*k + j
        lo, hi = max(6, first(120, m)), first(24, m+1) - 1
        if lo <= hi:
            ties.append((lo, hi, m))

print("All ties for N >= 6 (first N, last N, shared count):", sorted(ties))
print("N, benchmark, control, deficit:")
for N in (55, 70, 71, 100, 10**4, 10**8, 10**12):
    b, c = count(24, N), count(120, N)
    print(N, b, c, b-c)
print("Squared leading coefficients (numerator, denominator):",
      [(len(R[q])**2, q) for q in (24, 120)])
```
