```python
# Matched control: do the rank-52 budgets actually need the correction
# from *every* component, or does one star already eliminate them?
from math import isqrt
import numpy as np

Q, E, K = 10**8, 102, 52
D = np.arange(3, 106, dtype=np.int64)
lo = np.array([isqrt(Q*Q//int(d)) for d in D], dtype=np.int64)
lo2 = isqrt(Q*Q//2)
x = np.maximum(0, lo2-lo-1)
X = lo2+1-lo

js = np.arange(-12, 17, dtype=np.int64)
ss = np.arange(0, 76, dtype=np.int64)
P = np.minimum(2*x[0]*x[None, :]//Q-js[:, None]*Q//1000,
               (2*x[1]*x[None, :]-x[1]**2)//Q)
P[:, 0] = js*Q//1000
assert np.all(Q*(P[:, :, None]+P[:, None, :]) <= 2*x[:, None]*x[None, :])
p = P[:, None, :]
L = ss[None, :, None]*(Q//100)

def ceildiv(n, d):
    return -((-n)//d)

def local(b, cap):
    c = D-b
    B = ceildiv(c*X**2+b*(Q-lo)**2, Q)
    terms = []
    # For the forest weight a/(a+1), the local objective is convex in
    # a. Endpoints suffice even when the maximum direct degree is fixed.
    for a in (np.zeros_like(c), np.minimum(c, cap)):
        den = 2*(a+1)
        num = E*((B-a*p)*den+L*(a*(a-1)-b*den))
        val = ceildiv(num, den*np.maximum(1, c-2))
        if b:
            # No cap on free degree-two marks: require nonpositive cost.
            val = np.where(c == 2, np.where(num <= 0, -10**15, 10**15), val)
        terms.append(np.where(c <= 104, val, -10**15))
    return np.maximum(*terms)

groups = [(0, 2)] + [(g, g) for g in range(3, 15)] + [(15, 105)]
for marks in (False, True):
    result = []
    for low, high in groups:
        u = local(0, high)
        if marks:
            u = np.maximum(u, local(1, high))
        u = np.maximum.accumulate(u, axis=-1)
        # One star only; NO sum of corrections over components.
        ub = u-(Q-L)*D-L*(K+max(0, low-2))
        best = ub.min(axis=(0, 1))
        result.append(np.where(D >= low, best, -10**15))
    result = np.max(result, axis=0)
    valid = D <= (105 if marks else 104)
    i = np.where(valid)[0][np.argmax(result[valid])]
    print("optional marks" if marks else "leafless",
          "single-star control: excluded", int(np.sum((result <= 0)&valid)),
          "/", int(valid.sum()), "worst (Delta, numerator / 1e8)",
          (int(D[i]), int(result[i])))
    print("Delta 8,9,10:", result[5:8].tolist(),
          "unexcluded:", D[valid & (result > 0)].tolist())
```
