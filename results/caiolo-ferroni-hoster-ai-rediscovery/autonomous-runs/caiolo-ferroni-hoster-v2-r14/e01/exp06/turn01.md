```python
from functools import cache
from math import comb, factorial
from sympy import QQ
from sympy.polys.rings import ring

R, u, v = ring("u,v", QQ)
one, zero = R.one, R.zero

def choose(z, k):
    p = one
    for h in range(k):
        p *= z - h
    return p.quo_ground(QQ(factorial(k)))

def compute(family, m, q):
    planes = family == "planes"

    @cache
    def gaussian(a, i):
        if i == 0 or i == a:
            return one
        return gaussian(a - 1, i - 1) + q**i * gaussian(a - 1, i)

    @cache
    def multiplicity(a, d, i, j):
        if d == -1:  # ambient projection of dimension m for the planes
            b = choose(m, j)
        elif not planes and d == 3:
            b = (one, m, choose(m, 2), one)[j]
        else:
            b = comb(d, j)
        return gaussian(a, i) * q**((a - i) * j) * b

    @cache
    def flags(a, d, mask):
        if mask == 0:
            return one
        k = mask.bit_length()
        rest = mask ^ (1 << (k - 1))
        total = zero
        for i in range(min(k, a) + 1):
            j = k - i
            if (d >= 0 and j > d) or (planes and j == 0):
                continue
            total += multiplicity(a, d, i, j) * flags(i, j, rest)
        return total

    top = (2, -1) if planes else (3, 3)
    beta = [flags(*top, mask) for mask in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                beta[mask] = beta[mask] - beta[mask ^ bit]
    g = [zero, zero, zero]
    for s in range(16):  # stable subsets of ranks 1,...,4
        if not (s & (s << 1)):
            k = s.bit_count()
            g[k] = g[k] + beta[31 ^ s]
    return (*g, g[1]**2 - 4*g[0]*g[2])

def evaluate(p, U, V):
    return sum(c * U**i * V**j for (i, j), c in p.items())

def summarize(family, qshift):
    polys = compute(family, 4 + u, qshift)
    print(f"\n{family}: m=4+u, q={qshift}")
    for name, p in zip(("gamma0", "gamma1", "gamma2", "Delta"), polys):
        negatives = [(ij, c) for ij, c in p.items() if c < 0]
        print(name, "bidegree", (p.degree(u), p.degree(v)), "terms", len(p),
              "constant", p.get((0, 0), 0), "negative terms", len(negatives),
              "least coefficient", min(p.values()))
        if negatives:
            print("  first negative terms:", sorted(negatives)[:3])
    return polys

for family, q0 in (("planes", 2), ("conic", 5)):
    polys = summarize(family, q0 + v)
    for m, q in ((4, q0), (5, max(q0, 5)), (7, 11)):
        print("sample (m,q)", (m, q), "(gamma0,gamma1,gamma2,Delta)",
              tuple(evaluate(p, m - 4, q - q0) for p in polys))
    if family == "conic" and any(c < 0 for p in polys for c in p.values()):
        summarize(family, 4 + u + v)  # impose q >= m
```
