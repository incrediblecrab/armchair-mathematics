```python
from fractions import Fraction
from math import comb
import sympy as sp

u = sp.Symbol("u")

def rank_cut(a, b):
    block = [k for k in range(1, 9)
             for _ in range({3: a, 6: b}.get(k, 1))]
    def boundary(limit):
        return tuple(v for i, k in enumerate(block)
                     if (v := sum(k + l <= limit for l in block[i:])))
    return boundary(13), boundary(6)

def diagram(part):
    return {(i, j) for i, length in enumerate(part, 1)
            for j in range(i, i + length)}

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return out

def test(name, lam, mu):
    cells = sorted(diagram(lam) - diagram(mu))
    d = len(cells)
    x = max(c for c in cells if c[0] == cells[0][0])
    xbit = 1 << cells.index(x)

    # Row-major order is a linear extension. Enumerate its subset masks
    # that are ideals under the paper's row and column inequalities.
    ideals = [0]
    for k, (i, j) in enumerate(cells):
        pred = sum(1 << h for h, (r, c) in enumerate(cells[:k])
                   if r == i or c == j)
        bit = 1 << k
        ideals.extend([mask | bit for mask in ideals if mask & pred == pred])
    ids = {mask: h for h, mask in enumerate(ideals)}
    top = ids[(1 << d) - 1]
    marked = [h for h, mask in enumerate(ideals) if mask & xbit]
    edges = [[] for _ in cells]
    for hi, mask in enumerate(ideals):
        bits = mask
        while bits:
            bit = bits & -bits
            bits -= bit
            lo = ids.get(mask ^ bit)
            if lo is not None:
                edges[bit.bit_length() - 1].append((lo, hi))

    # D marks ideals containing x. Since B=ZD-DZ, g(s)=f(s+1)-f(s)
    # for f(s)=(Z^s D Z^(-s))[empty,top].
    left = [0] * len(ideals)
    right = left.copy()
    left[ids[0]] = right[top] = 1
    f0 = 0
    g, F = [], [left[top]]
    for s in range(d + 1):
        for group in edges:
            for lo, hi in group:
                left[hi] += left[lo]     # row times Z
                right[lo] -= right[hi]   # Z^(-1) times column
        f1 = sum(left[h] * right[h] for h in marked)
        g.append(f1 - f0)
        f0 = f1
        F.append(left[top])

    dg = differences(g)
    assert dg[d] == 0
    h = [(-1)**j * v for j, v in enumerate(dg[:d])]
    H = sp.Poly.from_list(h[::-1], u, domain=sp.ZZ)
    assert not H.is_zero
    chains = differences(F)
    assert chains[d + 1] == 0 and F[1] == 1 and F[2] == len(ideals)
    linear = sum(Fraction((-1)**(j-1) * chains[j], j)
                 for j in range(1, d + 1))
    assert linear == sum(Fraction(v, j + 1) for j, v in enumerate(h))

    R = H
    a = b = 0
    while R.eval(0) == 0:
        R = R.exquo(sp.Poly(u, u))
        a += 1
    while R.eval(1) == 0:
        R = R.exquo(sp.Poly(1-u, u))
        b += 1
    roots = R.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**8))
    # Integer coefficients of (1+z)^k R(z/(1+z)), in ascending order.
    k = R.degree()
    positive_axis = [sum(comb(k-j, i-j) * int(R.nth(j))
                         for j in range(i+1)) for i in range(k+1)]
    print(name, "lambda", lam, "mu", mu, "d", d, "x", x, flush=True)
    print("F(2), F(3), [t]F_core:", F[2], F[3], linear)
    print("deg H, endpoint multiplicities, deg R:", H.degree(), a, b, k)
    print("isolating intervals for R in [0,1]:", roots,
          "R(0), R(1):", R.eval(0), R.eval(1))
    print("transformed R coefficients:", positive_axis)
    if roots or R.eval(0) < 0:
        print("H power coefficients:", h)
    print(flush=True)

for a, b in [(2, 3), (3, 2)]:
    test(f"blocks({a},{b})", *rank_cut(a, b))
test("68-cell", (13,12,11,9,8,7,6,5,4,3,2), (7,3,2))
```
