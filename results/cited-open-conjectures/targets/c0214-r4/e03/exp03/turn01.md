```python
from fractions import Fraction
from itertools import product
from math import comb, factorial
import numpy as np

def binom(N, k):
    return comb(N, k) if 0 <= k <= N else 0

def determinant_values(A, B, C, M):
    n = A + B + C - M
    alpha, beta = (A, B + 1, C + 2), (M, 2, 2)
    cof = [0, 0, 0]
    values = [0]
    for t in range(1, n + 2):
        # Column 1 uses q=t-1; columns 2 and 3 use q=t-1-u.
        # Accumulate their signed minors over q=0,...,t-1.
        q = t - 1
        D = [[binom(q + a - b, a - b - i + j)
              for j, b in enumerate(beta)] for i, a in enumerate(alpha)]
        for i in range(3):
            r, s = (i + 1) % 3, (i + 2) % 3
            cof[i] += D[r][1] * D[s][2] - D[s][1] * D[r][2]
        values.append(sum(D[i][0] * cof[i] for i in range(3)))
    return values

def differences(values):
    c = []
    while values:
        c.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return c

def scaled_monomials(c):
    # Return the monomial coefficients of n! * sum_k c[k] binom(t,k).
    h, scale = [c[-1]], 1
    for k in reversed(range(len(c) - 1)):
        scale *= k + 1
        h = ([scale * c[k] - k * h[0]]
             + [h[i-1] - k * h[i] for i in range(1, len(h))]
             + [h[-1]])
    return h

Bs = (10, 16, 24, 32)
linear, cert, samples = {}, {}, {}
signs = [0, 0, 0]  # negative, zero, positive; nonconstant coefficients only
negative = []
for B in Bs:
    for A, C, M in product((B + 2, 2*B), (3, B//2, B - 2), (2, B//2, B - 3)):
        key = (A, B, C, M)
        n = A + B + C - M
        values = determinant_values(*key)
        c = differences(values)
        assert values[:2] == [0, 1] and c.pop() == 0 and len(c) == n + 1
        assert all(x > 0 for x in c[1:])
        lin = sum(Fraction(x if k % 2 else -x, k) for k, x in enumerate(c) if k)
        h = scaled_monomials(c)
        assert h[0] == 0 and Fraction(h[1], factorial(n)) == lin
        for r, x in enumerate(h[1:], 1):
            signs[1 + (x > 0) - (x < 0)] += 1
            if x < 0:
                negative.append((key, r, Fraction(x, factorial(n))))
        linear[key], cert[key], samples[key] = lin, c, values[:4]

# Independent strict-chain count. Padded row lengths (a,b,d) are ordered
# coordinatewise, so a 3D inclusive prefix sum computes Z; subtract I.
# Mask invalid intermediate partitions only AFTER all three prefix sums.
for B in Bs:
    for M in (2, B//2, B - 3):
        keys = [k for k in cert if k[1] == B and k[3] == M]
        a = np.arange(M, 2*B + 1)[:, None, None]
        b = np.arange(B + 1)[None, :, None]
        d = np.arange(B - 1)[None, None, :]
        valid = ((b == 0) | (a > b)) & ((d == 0) | (b > d))
        f = np.zeros(valid.shape, dtype=object)
        f[0, 0, 0] = 1
        for k in range(1, max(len(cert[key]) for key in keys)):
            g = f.cumsum(axis=0)
            np.cumsum(g, axis=1, out=g)
            np.cumsum(g, axis=2, out=g)
            g -= f
            g[~valid] = 0
            f = g
            for key in keys:
                A, _, C, _ = key
                expected = cert[key][k] if k < len(cert[key]) else 0
                assert f[A-M, B, C] == expected, (key, k, f[A-M, B, C], expected)

print("Shapes independently verified:", len(cert))
print("Cell-count range:", min(len(c)-1 for c in cert.values()), max(len(c)-1 for c in cert.values()))
print("Nonconstant monomial coefficients (negative, zero, positive):", signs)
for B in Bs:
    keys = [k for k in linear if k[1] == B]
    lo, hi = min(keys, key=linear.get), max(keys, key=linear.get)
    print("B", B, "linear min", lo, str(linear[lo]), "max", hi, str(linear[hi]))
lo = min(linear, key=linear.get)
print("Global linear minimum:", lo, str(linear[lo]), "P(0..3)", samples[lo], "c_n", cert[lo][-1])
pairs = [(linear[2*B, B, C, M], linear[B+2, B, C, M])
         for B in Bs for C in (3, B//2, B-2) for M in (2, B//2, B-3)]
print("Lengthening row 1 (decreased, equal, increased):",
      [sum(x < y for x,y in pairs), sum(x == y for x,y in pairs), sum(x > y for x,y in pairs)])
if negative:
    key, r, x = min(negative, key=lambda e: (e[1], len(cert[e[0]])))
    print("Verified witness (A,B,C,M), degree, coefficient:", key, r, str(x))
    print("Strict-chain certificate c_1,...,c_n:", cert[key][1:])
```
