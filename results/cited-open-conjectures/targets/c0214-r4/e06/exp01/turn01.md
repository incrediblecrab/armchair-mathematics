```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial
import numpy as np

def chain_vector(lo, hi, relaxed):
    axes = [np.arange(a, b + 1) for a, b in zip(lo, hi)]
    x = np.ix_(*axes)
    valid = np.ones(tuple(map(len, axes)), dtype=bool)
    for i in range(3):
        valid &= (x[i + 1] == 0) | (x[i] > x[i + 1])
    # Row 5 starts in column 5. Its first cell needs two cells of row 4;
    # its second normally needs three, but only two after relaxation.
    valid &= (x[4] == 0) | ((x[3] >= 2) if relaxed else (x[3] > x[4]))
    n = sum(hi) - sum(lo)
    f = np.zeros(valid.shape, dtype=object)
    f.flat[0] = 1
    c = [0]
    for k in range(1, n + 1):
        z = f
        for axis in range(5):
            z = z.cumsum(axis=axis)
        f = np.where(valid, z - f, 0)
        c.append(int(f.flat[-1]))
    assert c[1] == 1 and c[2] + 2 == int(valid.sum()) and c[n] > 0
    return c

def slope(c):
    return sum(Fraction((-1)**(k-1) * c[k], k) for k in range(1, len(c)))

def scaled_monomials(c):
    n = len(c) - 1
    scale = factorial(n)
    out = [0] * (n + 1)
    falling = [1]
    for k, ck in enumerate(c):
        w = ck * (scale // factorial(k))
        for j, a in enumerate(falling):
            out[j] += w * a
        falling = [a - k*b for a, b in zip([0] + falling, falling + [0])]
    return out

def completion_check(lo, hi, t):
    # Independently enumerate rows of the four-row core, not threshold ideals.
    start = [i + 1 + lo[i] for i in range(4)]
    end = [i + hi[i] for i in range(4)]
    rows = [list(combinations_with_replacement(range(t), hi[i] - lo[i]))
            for i in range(4)]
    counts = [1] * len(rows[0])
    for i in range(1, 4):
        overlap = [(j - start[i-1], j - start[i])
                   for j in range(max(start[i-1], start[i]), min(end[i-1], end[i]) + 1)]
        counts = [sum(count for a, count in zip(rows[i-1], counts)
                      if all(a[p] <= b[q] for p, q in overlap)) for b in rows[i]]
    full = relaxed = 0
    for b, count in zip(rows[3], counts):
        u, v = b[5-start[3]], b[6-start[3]]
        w = comb(t-u+1, 2)
        relaxed += count * w
        full += count * (w - comb(v-u+1, 2))
    return full, relaxed

def evaluate(c, t):
    return sum(c[k] * comb(t, k) for k in range(min(t, len(c)-1) + 1))

results = []
signs = [0, 0, 0]  # positive, zero, negative nonconstant coefficients of P
print("W B M n | full slope | relaxed slope | removed slope | removed/relaxed", flush=True)
for W in (14, 18, 22):
    for B in (5, 8):
        for M in (5, W//2):
            lo = (W-5, M, 2, 0, 0)
            hi = (W, W-2, W-4, B, 2)
            c = chain_vector(lo, hi, False)
            r = chain_vector(lo, hi, True)
            L, R = slope(c), slope(r)
            n = len(c)-1
            a = scaled_monomials(c)
            assert a[0] == 0 and Fraction(a[1], factorial(n)) == L
            for t in (2, 3):
                assert completion_check(lo, hi, t) == (evaluate(c, t), evaluate(r, t))
            signs = [s + v for s, v in zip(signs, (
                sum(z > 0 for z in a[1:]), sum(z == 0 for z in a[1:]),
                sum(z < 0 for z in a[1:])))]
            ratio = (R-L)/R if R else None
            results.append(((W,B,M), L, R-L, ratio))
            print(W, B, M, n, "|", L, "|", R, "|", R-L, "|", ratio, flush=True)
            if any(z < 0 for z in a):
                print("CANDIDATE lambda, mu, c[1:]:", hi, lo[:3], c[1:])
                print("negative coefficients:",
                      [(j, Fraction(z, factorial(n))) for j, z in enumerate(a) if z < 0])
print("Full polynomial coefficient counts (+,0,-), excluding constants:", signs)
print("Smallest full slope:", min(results, key=lambda row: row[1])[:2])
if all(row[3] is not None for row in results):
    row = max(results, key=lambda row: row[3])
    print("Largest removed fraction:", row[0], row[3])
```
