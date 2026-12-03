```python
from fractions import Fraction as F
from math import comb, factorial, prod

def mul_linear(a, b):
    # Ascending coefficients; multiply by t+b.
    return [b*a[0]] + [a[i-1] + b*a[i] for i in range(1, len(a))] + [a[-1]]

def strict_chains(p, r):
    lam = (p, *range(r-1, 0, -1))
    cells = [(i, j) for i, length in enumerate(lam)
             for j in range(i, i+length) if (i, j) != (0, 0)]
    index = {c: k for k, c in enumerate(cells)}
    need = [sum(1 << index[c] for c in ((i-1, j), (i, j-1)) if c in index)
            for i, j in cells]
    n = len(cells)
    full = (1 << n) - 1
    ideals, ids = [0], {0: 0}
    edges = [[] for _ in cells]
    for a, mask in enumerate(ideals):
        missing = full ^ mask
        while missing:
            bit = missing & -missing
            missing -= bit
            k = bit.bit_length() - 1
            if need[k] & mask != need[k]:
                continue
            new = mask | bit
            if new not in ids:
                ids[new] = len(ideals)
                ideals.append(new)
            edges[k].append((a, ids[new]))

    v = [0] * len(ideals)
    v[0] = 1
    counts = [0]
    for _ in range(n):
        w = v.copy()
        # Each inclusion is traversed once, adding its new cells in row order.
        for group in edges:
            for a, b in group:
                w[b] += w[a]
        v = [s - old for s, old in zip(w, v)]
        counts.append(v[ids[full]])
    return counts

def scaled_coefficients(c):
    n = len(c)-1
    scale = factorial(n)
    out = [0]*(n+1)
    basis = [1]
    for j in range(1, n+1):
        basis = mul_linear(basis, 1-j)
        m = c[j]*(scale // factorial(j))
        for k, x in enumerate(basis):
            out[k] += m*x
    return out, scale

def beta(a, b):
    return F(1, a*comb(a+b-1, b-1))

def predicted(p, r):
    return (2**(r-1) + F(r-p+1, p-1))*beta(p, r)

def check_staircase_product(r, out, scale):
    # Removing the unique minimum gives P(t)-P(t-1) for the full staircase.
    a = b = [1]
    den = 1
    for i in range(1, r+1):
        for j in range(i, r+1):
            a = mul_linear(a, i+j-2)
            b = mul_linear(b, i+j-3)
            den *= i+j-1
    assert a[-1] == b[-1]
    assert all(den*x == scale*(u-v) for x, u, v in zip(out, a, b))

shapes = positives = zeros = 0
for r in range(2, 14):
    for extension in ((0, 1, 3, 8, 16) if r <= 9 else (0,)):
        p = r + extension
        c = strict_chains(p, r)
        a, den = scaled_coefficients(c)
        linear = F(a[1], den)
        assert linear == sum((F((-1)**(j-1)*v, j) for j, v in enumerate(c[1:], 1)), F(0))
        assert linear == predicted(p, r), (p, r, linear, predicted(p, r))
        if p == r:
            check_staircase_product(r, a, den)
            print("staircase r, cells, linear, fraction of base remaining:",
                  r, len(c)-1, linear, r*linear)
        if (p, r) in ((3, 3), (6, 3)):
            print("certificate (p,r), strict-chain counts c_1,...,c_d:",
                  (p, r), c[1:])
        if min(a) < 0:
            k = next(k for k, x in enumerate(a) if x < 0)
            raise ArithmeticError(("negative coefficient", p, r, k, F(a[k], den), c))
        assert a[0] == 0
        shapes += 1
        positives += sum(x > 0 for x in a[1:])
        zeros += a[1:].count(0)

print("direct full polynomials, positive nonconstant coefficients, zero nonconstant coefficients:",
      shapes, positives, zeros)
for r in (16, 32, 64, 128):
    # Sum negative beta contributions separately; do not obtain N by subtraction.
    N = sum((2**(r-j-1) - (j == 1))*F(j, 2*r-j)*beta(r-j, r)
            for j in range(1, r))
    A = F(1, r)
    assert A-N == predicted(r, r) > 0
    print("r, exact fraction of base left after cancellation:", r, (A-N)/A)
```
