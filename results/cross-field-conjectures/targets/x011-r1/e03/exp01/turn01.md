```python
from collections import Counter
from itertools import product
from math import comb, lcm
import sympy as sp

r, w = sp.symbols("r w")
Q = sp.Rational
beta, umax = Q(35, 16), Q(823, 1225)  # u=t^2 < umax

def bernstein(poly):
    # Tensor Bernstein coefficients of bidegree (4,2), positively rescaled.
    terms = sp.Poly(poly, r, w, domain=sp.QQ).terms()
    assert all(a <= 4 and b <= 2 for (a, b), _ in terms)
    B = [[sum((c * Q(comb(i, a)*comb(j, b), comb(4, a)*comb(2, b))
               for (a, b), c in terms if a <= i and b <= j), sp.S.Zero)
          for j in range(3)] for i in range(5)]
    den = lcm(*(int(x.q) for row in B for x in row))
    return tuple(tuple(int(den*x) for x in row) for row in B)

def halves(row):
    # Exact midpoint de Casteljau subdivision, scaled by 2^degree.
    levels = [row]
    while len(levels[-1]) > 1:
        v = levels[-1]
        levels.append(tuple(x+y for x, y in zip(v, v[1:])))
    n = len(row)-1
    return (tuple(levels[i][0] << (n-i) for i in range(n+1)),
            tuple(levels[n-i][-1] << i for i in range(n+1)))

def split_rows(B):
    return tuple(zip(*(halves(row) for row in B)))

def quarters(B):
    for half_transposed in split_rows(tuple(zip(*B))):
        yield from split_rows(tuple(zip(*half_transposed)))

for k in range(8):
    counts = Counter()
    for j, e in product(range(k+1), (-1, 1)):
        b = 2*j-k
        sign = 1 if 2*b+e > 0 else -1
        counts[sign*b, sign*e] += comb(k, j)
    # Each |2j-k+er| is affine on [0,1]; the order at 1/2 holds throughout.
    keys = sorted(counts, key=lambda ab: 2*ab[0]+ab[1])
    knots = [a+b*r for a, b in keys]
    for x, y in zip(knots, knots[1:]):
        assert all((y-x).subs(r, v) >= 0 for v in (0, 1))
    masses = [Q(counts[key], 2**(k+1)) for key in keys]
    D = 8-(k+r)**2/8
    A = sum(m*x for m, x in zip(masses, knots))
    p = M = sp.S.Zero
    stats = [0, 0, 0]  # H-certified leaves, excluded leaves, maximum depth

    for idx, (lo, mass) in enumerate(zip(knots, masses)):
        hi = knots[idx+1] if idx+1 < len(knots) else 8
        tau = lo+(hi-lo)*w
        p += mass
        M += mass*lo**2
        A = sp.expand(A-mass*lo)

        # At the minimizer, uD = E[(tau^2-X^2)_+] = V.
        # The minimized objective becomes L=E[max(tau,X)].
        V = p*tau**2-M
        L = A+p*tau
        H = beta**2*(D+V)-D*L**2
        U = V-umax*D

        def certify(B, C, ir=0, iw=0, depth=0):
            stats[2] = max(stats[2], depth)
            if min(map(min, B)) >= 0:
                stats[0] += 1
                return
            if min(map(min, C)) >= 0:
                stats[1] += 1
                return
            for i, j in product((0, 1), repeat=2):
                if B[-i][-j] < 0 and C[-i][-j] < 0:
                    at = {r: Q(ir+i, 2**depth), w: Q(iw+j, 2**depth)}
                    u = (V/D).subs(at)
                    q = 1/(1+u)
                    assert 0 < u < umax
                    print("FAIL: q, ell, tau*, infimum, squared excess:",
                          q, k+at[r], tau.subs(at), L.subs(at),
                          L.subs(at)**2-beta**2*(1+u))
                    raise SystemExit
            if depth == 18:
                raise RuntimeError(("unresolved box", k, idx, ir, iw, depth))
            for h, (B1, C1) in enumerate(zip(quarters(B), quarters(C))):
                certify(B1, C1, 2*ir+h//2, 2*iw+h%2, depth+1)

        certify(bernstein(H), bernstein(U))
    print("k, H leaves, excluded leaves, max depth:", k, *stats)

# For tau>=8 every shell is active, so stationarity would require
# tau^2=k+r^2+uD <= 8+8*umax < 64. Thus no minimizer was omitted.
assert 8+8*umax < 64
# D=0 only at ell=8, where the infimum is E|R_8|.
endpoint = sum(Q(comb(8, j), 256)*abs(2*j-8) for j in range(9))
assert endpoint == beta
print("PASS: entire requested domain certified; ell=8 infimum =", endpoint)
```
