```python
from functools import cache
from fractions import Fraction
from math import factorial
import sympy as sp

X = sp.Symbol("Q")
TOP = (5, 5, 6)

@cache
def gb(n, k, v):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1, k-1, v) + v**k * gb(n-1, k, v)

def gamma(q, Q):
    @cache
    def children(i, a, s, r):
        out = []
        for j in range(min(i, r)+1):
            t = r-j
            if t > s:
                continue
            for b in range(min(a, j)+1):
                z = sum((-1)**e * q**(e*(e-1)//2) *
                        gb(a-b, e, q) * gb(i-b-e, j-b-e, Q)
                        for e in range(min(a-b, j-b)+1))
                n = gb(s, t, q) * q**((a-b)*t) * gb(a, b, q) * z
                if n:
                    out.append(((j, b, t), n))
        return out

    @cache
    def flags(u, mask):
        if not mask:
            return 1
        r = mask.bit_length()
        lower = mask ^ (1 << (r-1))
        return sum(n * flags(v, lower) for v, n in children(*u, r))

    h = [flags(TOP, mask) for mask in range(32)]
    assert h[1] == gb(5, 1, Q) + gb(11, 1, q) - gb(5, 1, q)
    if Q == q:
        for mask, value in enumerate(h):
            n, expected = 11, 1
            for r in range(5, 0, -1):
                if mask & (1 << (r-1)):
                    expected *= gb(n, r, q)
                    n = r
            assert value == expected
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    return tuple(sum(h[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == k)
                 for k in range(3))

def interpolate(values):
    out, basis = sp.Poly(0, X, domain=sp.QQ), sp.Poly(1, X, domain=sp.QQ)
    for k in range(len(values)):
        out += basis * sp.Rational(values[0], factorial(k))
        basis *= sp.Poly(X-k, X, domain=sp.QQ)
        values = [b-a for a, b in zip(values, values[1:])]
    return out.set_domain(sp.ZZ)

# Each step i -> j has Q-degree <= j(i-j) <= binom(i,2)-binom(j,2).
# Thus 11 exact evaluations recover each gamma coefficient identically.
for q in (2, 3, 4, 5, 7, 8, 9, 11, 16, 31):
    gs = tuple(interpolate(list(col)) for col in
               zip(*(gamma(q, Q) for Q in range(11))))
    assert tuple(g.eval(q) for g in gs) == gamma(q, q)
    assert tuple(g.eval(q*q+1) for g in gs) == gamma(q, q*q+1)
    A, B, C = gs
    D = B*B - 4*A*C
    roots = D.intervals(inf=q*q, eps=sp.Rational(1, 100))
    bound = max([q*q] + [interval[1] for interval, mult in roots])
    m, tests = 2, []
    while m <= 10 or q**(m-1) <= bound:
        a, b, c = (int(g.eval(q**m)) for g in gs)
        d = b*b-4*a*c
        assert min(a, b, c) > 0
        tests.append((m, d, Fraction(d, b*b)))
        if d <= 0 or (m == 2 and q in (2, 3)):
            print("instance", (q, m), "gamma", (a,b,c),
                  "H ascending", (a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a),
                  "D", d)
        m += 1
    best = min(tests, key=lambda row: row[2])
    print("q", q, "deg(D)", D.degree(), "LC", D.LC(),
          "D(q^2) sign", sp.sign(D.eval(q*q)),
          "isolators Q>=q^2", roots, "negative powers", [m for m,d,_ in tests if d<0],
          "smallest sampled D/B^2: m, ratio", best[0], float(best[2]), flush=True)
    if q in (2, 3):
        print("gamma coefficient polynomials (ascending powers of Q):",
              [g.all_coeffs()[::-1] for g in gs], flush=True)
```
