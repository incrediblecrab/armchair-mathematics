```python
from functools import lru_cache
from time import monotonic
import signal
import numpy as np
import sympy as S

start = monotonic()
x = S.symbols("x")
X = S.Poly(x, x, domain=S.ZZ)

@lru_cache(None)
def phi(j):
    return S.Poly(S.cyclotomic_poly(j, x, polys=True), x, domain=S.ZZ)

R = [r for r in range(3, 1501, 2)
     if not S.isprime(r) and S.mobius(r) and S.totient(r) <= 480]
orders = [j for j, d in enumerate(S.sieve.totientrange(1, 2*240**2+1), 1)
          if d <= 240]
divisors = [(j, phi(j), int(phi(j).eval(2))) for j in orders]
T = [2*X**0, X]
for i in range(2, 121):
    T.append(X*T[-1] - T[-2])

data = {}
constant = {}
for r in R:
    s = phi(r) + phi(2*r)
    E = S.Poly.from_list([a//2 for a in s.all_coeffs()[::2]], x, domain=S.ZZ)
    assert 2*E.compose(X**2) == s
    h, indices, value = E, [], int(E.eval(2))
    for j, f, v in divisors:
        while f.degree() <= h.degree() and value % v == 0:
            q, rem = h.div(f, auto=False)
            if not rem.is_zero:
                break
            h, value = q, value//v
            indices.append(j)
    if h.degree() == 0:
        assert h.is_one
        constant[r] = indices
        continue
    a = h.all_coeffs()
    d = h.degree()//2
    assert len(a) == 2*d+1 and a == a[::-1]
    H = a[d]*X**0 + sum((a[d-i]*T[i] for i in range(1, d+1)), 0*X)
    assert H.degree() == d and H.is_monic
    data[r] = h, H, indices

# For z a root of H, x^4-z*x^2+1 has degree-four splitting field
# exactly when z+2, z-2, and their product are all nonsquares in Q(z).
# A simple root of H modulo ell gives an embedding into Q_ell.
sq = {}
for r, (h, H, C) in data.items():
    co = list(map(int, H.all_coeffs()))
    W = [None]*3
    for ell in S.primerange(3, 3000):
        points = np.arange(ell, dtype=np.int64)
        val = np.ones_like(points)
        der = np.zeros_like(points)
        for c in co[1:]:
            der = (der*points+val) % ell
            val = (val*points+c%ell) % ell
        for t in points[(val == 0) & (der != 0)]:
            t = int(t)
            for i, b in enumerate((t+2, t-2, t*t-4)):
                if W[i] is None and pow(b, (ell-1)//2, ell) == ell-1:
                    W[i] = (ell, t)
        if all(W):
            break
    sq[r] = W
print("constant cases (orders in E):", constant)
print("three nonsquare certificates:", sum(all(w) for w in sq.values()),
      "out of", len(data), "unfinished:", [r for r,w in sq.items() if not all(w)],
      "largest witness prime:", max(u[0] for w in sq.values() for u in w if u),
      flush=True)

class FactorTimeout(Exception):
    pass

def stop(signum, frame):
    raise FactorTimeout

signal.signal(signal.SIGALRM, stop)
proved, split, unfinished = [], {}, []
for r in sorted(data, key=lambda r: data[r][1].degree()):
    H = data[r][1]
    left = 250-(monotonic()-start)
    if left < 0.1:
        unfinished.append(r)
        continue
    signal.setitimer(signal.ITIMER_REAL, min(left, 3.0))
    try:
        unit, fs = H.factor_list()
        if unit == 1 and fs == [(H, 1)]:
            proved.append(r)
        else:
            split[r] = [(f.degree(), e) for f,e in fs]
    except FactorTimeout:
        unfinished.append(r)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
print("trace polynomials proved irreducible:", len(proved), "split:", split,
      "unfinished exact factorizations:", unfinished, flush=True)

r, p = 57, 19
h, H, C = data[r]
assert C == [12]
assert phi(r*p)+phi(2*r*p) == 2*phi(24)*phi(456)*h.compose(X**(2*p))
print("example (n,m):", (r*p,2*r*p), "h:", h.as_expr(), "H:", H.as_expr(),
      "squareclass witnesses (+2,-2,product):", sq[r])
for ell in S.primerange(2, 500):
    F = H.set_modulus(ell)
    if F.is_irreducible:
        print("H has irreducible reduction modulo", ell)
        break
for ell in range(2*p+1, 30000, 2*p):
    if not S.isprime(ell):
        continue
    F = h.set_modulus(ell)
    if F.gcd(F.diff()).degree() != 0:
        continue
    root = next((t for t in range(2, (ell+1)//2)
                 if pow(t,(ell-1)//p,ell) != 1 and
                 sum(int(c)*pow(t,2*i,ell)
                     for i,c in enumerate(reversed(h.all_coeffs()))) % ell == 0), None)
    if root is not None:
        print("p-th-power exclusion (p,ell,root,residue):",
              (p,ell,root,pow(root,(ell-1)//p,ell)))
        break
print("elapsed:", round(monotonic()-start,1))
```
