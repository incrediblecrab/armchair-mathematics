```python
import sympy as sp
from functools import cache
from math import comb

q = sp.symbols("q")
def P(a):
    return sp.Poly(a, q, domain=sp.ZZ)

zero, one, Q = P(0), P(1), P(q)

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k) + Q**(n-k)*gaussian(n-1, k-1)

# Z is the action of zeta on functions constant on each rank/type.
states = [(0, "I")] + [(r, t) for r in range(1, 7) for t in ("I", "A")] + [(7, "A")]
N = len(states)
def extensions(s, t):
    i, u = s
    j, v = t
    if i >= j:
        return one if s == t else zero
    if j == 7:
        return one
    if v == "I":
        return P(gaussian(6-i, j-i).eval(2)) if u == "I" else zero
    all_q = gaussian(7-i, j-i)
    return all_q - gaussian(6-i, j-i) if u == "I" else all_q

Z = [[extensions(s, t) for t in states] for s in states]
mu = [[zero for _ in states] for _ in states]
for i in range(N):
    mu[i][i] = one
    for j in range(i+1, N):
        mu[i][j] = -sum((mu[i][k]*Z[k][j] for k in range(i, j)), zero)

# Compute the top column of -bar((chi^rev)^sgn)^(-1).
# The x^e coefficient of chi^rev is the sum of mu[i,k]*Z[k,j]
# over k with rank(k)-rank(i)=e. Division by x-1 is a negative prefix sum.
H = [None]*N
H[-1] = [one]
for i in reversed(range(N-1)):
    r = states[i][0]
    H[i] = [zero]*(7-r)
    for j in range(i+1, N):
        d = states[j][0]-r
        if d == 0:
            continue
        c = [zero]*(d+1)
        for k in range(i, j+1):
            c[states[k][0]-r] += mu[i][k]*Z[k][j]
        assert sum(c, zero) == zero
        prefix = zero
        for e in range(d):
            prefix += c[e]
            reduced = (-1)**(d+1)*prefix
            for f, h in enumerate(H[j]):
                H[i][e+f] += reduced*h

h = H[0]
assert h == h[::-1]
rem = h.copy()
g = []
for k in range(4):
    g.append(rem[k])
    for j in range(7-2*k):
        rem[k+j] -= comb(6-2*k, j)*g[k]
assert all(a.is_zero for a in rem)

a, b, c, d = g
D = b**2*c**2 - 4*a*c**3 - 4*b**3*d - 27*a**2*d**2 + 18*a*b*c*d
for k, p in enumerate(g):
    print("gamma", k, "coefficients in ascending powers of q:", p.all_coeffs()[::-1])
    print("  minimum coefficient after shift q=4+u:", min(p.shift(4).all_coeffs()))
print("discriminant degree, leading coefficient:", D.degree(), D.LC())
shifted = D.shift(4).all_coeffs()
print("D(4+u): positive/zero/negative coefficient counts:",
      sum(1 for v in shifted if v > 0), shifted.count(0), sum(1 for v in shifted if v < 0))
print("D(4+u): minimum coefficient:", min(shifted))
for v in (4, 8):
    print("q =", v, "gamma =", [p.eval(v) for p in g], "D =", D.eval(v))

if min(shifted) >= 0 and D.eval(4) > 0:
    print("Exact negative-discriminant locus on [4,infinity): empty.")
else:
    boxes = D.intervals(inf=4, eps=sp.Rational(1, 1024))
    print("All discriminant root isolators on [4,infinity), with multiplicities:", boxes)
    last = max([sp.Integer(4)] + [hi for ((lo, hi), mult) in boxes])
    v = 4
    while True:
        sign = sp.sign(D.eval(v))
        print("field size", v, "discriminant sign", sign)
        if sign <= 0:
            print("  H ascending:", [p.eval(v) for p in h], "D =", D.eval(v))
        if v > last:
            print("All larger fields have the same discriminant sign:", sign)
            break
        v *= 2
```
