```python
from fractions import Fraction
from math import comb, factorial, lcm
import numpy as np

b = 9
H = {}
print("lambda=(10+L,9,8,7), mu=(m); H=[t]|ShPP(t-1)|")
print("m | H(0) | H(last L) | last L | degree of P | positive/negative Newton coefficients")

for m in range(1, b + 1):
    d = 4*b - 2 - m  # cell count at L=0
    last = d + 1
    max_k = d + last
    D = lcm(*range(1, max_k + 1))
    dims = (b + 2 + last, b + 1, b, b - 1)
    r, s, u, v = np.ogrid[tuple(slice(n) for n in dims)]
    valid = ((r > s) | (s == 0)) & ((s > u) | (u == 0)) & ((u > v) | (v == 0))
    c = np.zeros(dims, dtype=object)
    c[m, 0, 0, 0] = 1
    numer = [0] * (last + 1)
    chains = [[] for _ in numer]

    # One strict inclusion step is the coordinatewise prefix sum minus identity.
    for k in range(1, max_k + 1):
        nxt = c
        for axis in range(4):
            nxt = nxt.cumsum(axis=axis)
        nxt -= c
        nxt[~valid] = 0
        c = nxt
        weight = (1 if k % 2 else -1) * (D // k)
        for L, ck in enumerate(c[b+1:, b, b-1, b-2]):
            if k <= d + L:
                chains[L].append(ck)
                numer[L] += weight * ck
            else:
                assert ck == 0

    vals = [Fraction(n, D) for n in numer]
    H[m] = vals
    for L, h in enumerate(vals):
        if h < 0:
            den = lcm(*range(1, d + L + 1))
            print("COUNTEREXAMPLE:", (b+1+L, b, b-1, b-2), (m,),
                  "C_1,...,C_d =", chains[L], "D =", den, "D*H =", den*h)
            raise SystemExit

    # Appending L cells at the top-right tip makes
    # P(L)=(L+1)...(L+d)H(L) a polynomial of degree at most d-1.
    # Its Newton coefficients certify the sign on ALL integer L>=0.
    dif = [h * (factorial(L+d)//factorial(L)) for L, h in enumerate(vals)]
    assert all(x.denominator == 1 for x in dif)
    dif = [int(x) for x in dif]
    newton = []
    while dif:
        newton.append(dif[0])
        dif = [y-x for x, y in zip(dif, dif[1:])]
    assert newton[d:] == [0, 0]
    deg = max(i for i, x in enumerate(newton) if x)
    print(m, vals[0], vals[-1], last, deg,
          (sum(x > 0 for x in newton), sum(x < 0 for x in newton)),
          sep=" | ", flush=True)

common = min(map(len, H.values()))
increasing_in_z = 0
for L in range(common):
    U = H[b][L]
    V = H[b-1][L] - U
    W = U + 2*V - H[b-2][L]
    assert all(H[b-z][L] == U + z*V - comb(z, 2)*W for z in range(b-1))
    increasing_in_z += all(V-z*W > 0 for z in range(b-2))
    if L in (0, common-1):
        print("L,U,V,W =", L, U, V, W)
print("Quadratic verified at", common, "lengths; strictly increasing in z at", increasing_in_z)
```
