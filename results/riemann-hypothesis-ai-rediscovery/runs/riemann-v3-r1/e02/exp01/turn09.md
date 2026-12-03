```python
from fractions import Fraction as F
from math import comb, gcd
import sympy as sp

s, w, t = sp.symbols("s w t")
Q = ((s - F(1, 2) - t)**2 + 1) * ((s - F(1, 2) + t)**2 + 1)
A = 4*t**2 + 3
D, E = 4*t**2 - 4*t + 5, 4*t**2 + 4*t + 5
assert sp.expand(Q.subs(s, 1-s) - Q) == 0
assert sp.expand(D*E - (A**2 + 16)) == 0
X = Q.subs(s, 1/(1-w)) / Q.subs(s, 1)
numer = (D - 2*A*w + E*w**2) * (E - 2*A*w + D*w**2)
assert sp.cancel(X * D*E*(1-w)**4 - numer) == 0
print("Verified symbolic quartet factorization for X(w).")

for L in (10, 100, 1000, 10000):
    # t = 1/L. The reciprocal mapped zeros in one half-plane
    # are (a+bi)/p and (a+bi)/q.
    a, b = 3*L**2 + 4, -4*L**2
    p, q = 5*L**2 - 4*L + 4, 5*L**2 + 4*L + 4
    g = gcd(gcd(a, b), gcd(p, q))
    a, b, p, q = (z//g for z in (a, b, p, q))

    # Independently compute the first 12 coefficients by the given recurrence.
    B = sp.Poly(Q.subs({t: sp.Rational(1, L), s: 1+s}), s)
    bk = [F(B.nth(k) / B.nth(0)) for k in range(5)]
    assert all(v > 0 for v in bk)
    c = [F(1)] + [sum(comb(n-1, k-1)*bk[k] for k in range(1, min(n, 4)+1))
                    for n in range(1, 13)]
    rec = []
    for n in range(12):
        rec.append((n+1)*c[n+1] - sum(c[k]*rec[n-k] for k in range(1, n+1)))

    x, y, P, H = 1, 0, 1, 1
    for d in range(1, 2501):
        x, y = a*x - b*y, b*x + a*y
        P, H = P*p, H*q
        num, den = 4*P*H - 2*x*(P+H), P*H
        if d <= len(rec):
            assert rec[d-1] == F(num, den)
        assert num != 0
        if num < 0:
            floor_micro = 10**6*num // den
            print(f"t=1/{L}: all a_n > 0 for 0 <= n < {d-1}; "
                  f"first negative n={d-1}, floor(10^6 a_n)={floor_micro}")
            break
    else:
        raise AssertionError("No negative coefficient found within cutoff")
```
