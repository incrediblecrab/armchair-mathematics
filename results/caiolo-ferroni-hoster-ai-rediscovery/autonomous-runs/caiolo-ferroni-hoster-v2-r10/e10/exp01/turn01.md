```python
from functools import cache
from math import comb
from sympy import Poly, QQ, factorint, symbols

def compute(q):
    n, blocks = q**4, q**16

    @cache
    def gauss(d, k):
        if not 0 <= k <= d:
            return 0
        if k == 0 or k == d:
            return 1
        return gauss(d-1, k-1) + q**k * gauss(d-1, k)

    def below(d, j, u, v):
        return gauss(d, u) * comb(j, v)

    # Each designated coatom swallows its rank-four Q-flats exactly once.
    h = [below(8, n, 4-j, j) - blocks * below(4, 1, 4-j, j)
         for j in range(5)]
    assert min(h) >= 0

    # (actual matroid rank, projective vector dimension, free-set size)
    types = ([(r, r-j, j) for r in range(4) for j in range(r+1)]
             + [(4, 4-j, j) for j in range(5)]
             + [(4, 4, 1), (5, 8, n)])
    m = len(types)
    rank = [t[0] for t in types]
    Z = [[0]*m for _ in types]
    for i, (r, u, v) in enumerate(types):
        Z[i][i] = 1
        for k, (s, d, j) in enumerate(types):
            if r < s:
                Z[i][k] = (below(d, j, u, v) if r < 4 else
                           blocks if (u, v) == (4, 1) else h[v])

    # Z[i,k] counts type-i flats below a fixed type-k flat.
    # This orientation makes incidence convolution ordinary matrix multiplication.
    mu = [[0]*m for _ in types]
    for i in range(m):
        mu[i][i] = 1
        for j in range(i+1, m):
            mu[i][j] = -sum(mu[i][k]*Z[k][j] for k in range(i, j))

    def dual_chow(x):
        # (chi^rev)^sgn = (mu^rev * zeta)^sgn; solve H * bar(kernel) = -I.
        H = [1]
        for j in range(1, m):
            value = 0
            for i in range(j):
                numerator = (-1)**(rank[j]-rank[i]) * sum(
                    mu[i][k] * x**(rank[k]-rank[i]) * Z[k][j]
                    for k in range(i, j+1))
                reduced, remainder = divmod(numerator, x-1)
                assert remainder == 0
                value += H[i] * reduced
            H.append(value)
        return H[-1]

    a, c = dual_chow(0), dual_chow(-1)
    b, rem = divmod(dual_chow(2) - 81*a - 4*c, 18)
    assert rem == 0
    for x in (-2, 3):  # five distinct exact evaluations determine the quartic
        assert dual_chow(x) == a*(1+x)**4 + b*x*(1+x)**2 + c*x*x

    # Independent flag-h computation, with no kernel or polynomial evaluations.
    @cache
    def flag(d, j, ranks):
        if not ranks:
            return 1
        r = ranks[-1]
        return sum(below(d, j, r-v, v) * flag(r-v, v, ranks[:-1])
                   for v in range(max(0, r-d), min(j, r)+1))

    def beta(d, j, mask):
        return sum((-1)**(mask.bit_count()-s.bit_count()) *
                   flag(d, j, tuple(i+1 for i in range(3) if s & (1 << i)))
                   for s in range(8) if (s & mask) == s)

    def W(d, j):
        return (beta(d, j, 7), sum(beta(d, j, s) for s in (3, 5, 6)),
                beta(d, j, 2))

    local = [(blocks, W(4, 1)), (-1, W(8, n))]
    local += [(h[j], W(4-j, j)) for j in range(5)]
    assert (a, b, c) == tuple(sum(k*w[i] for k, w in local) for i in range(3))
    return a, b, c, b*b - 4*a*c

def sturm_certificate(a, b, c):
    x = symbols("x")
    p = Poly.from_list([a, 4*a+b, 6*a+2*b+c, 4*a+b, a], x, domain=QQ)
    chain = p.sturm()
    right = [1 if f.LC() > 0 else -1 for f in chain]
    left = [s*(-1)**f.degree() for s, f in zip(right, chain)]
    def variations(signs):
        return sum(i != j for i, j in zip(signs, signs[1:]))
    return {"gcd_degree": p.gcd(p.diff()).degree(), "-inf": left, "+inf": right,
            "real_roots": variations(left) - variations(right)}

q = 2**32
a, b, c, D = compute(q)
print("requested q =", q)
for name, value in zip(("a", "b", "c", "b^2-4ac"), (a, b, c, D)):
    print(name, "=", value)
print("floors of a/q^22, 2b/q^21, c/q^21, D/q^43:",
      a//q**22, (2*b)//q**21, c//q**21, D//q**43)
print("quartic Sturm certificate:", sturm_certificate(a, b, c))

# Locate a smaller reproducible witness within exactly the same family.
positive, zero, negative = [], [], []
for s in range(2, 129):
    if len(factorint(s)) == 1:
        values = compute(s)
        (positive if values[3] > 0 else negative if values[3] < 0 else zero).append(s)
print("prime powers through 128 by discriminant sign:",
      {"+": positive, "0": zero, "-": negative})
if negative:
    s = negative[0]
    values = compute(s)
    print("first negative: q, (a,b,c,D) =", s, values)
    print("quartic Sturm certificate:", sturm_certificate(*values[:3]))
```
