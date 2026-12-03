```python
from collections import Counter
from itertools import permutations
from functools import lru_cache
import sympy as S

q = S.symbols("q")
def poly(x):
    return S.Poly(x, q, domain=S.ZZ)

# Power-sum coordinates in the order (1,1,1), (2,1), (3).
m21 = (0, 1, -1)
m111 = (S.Rational(1, 6), S.Rational(-1, 2), S.Rational(1, 3))
diag = (6/(1+q)**3, 2/((1+q)*(1+q**2)), 3/(1+q**3))
def ip(a, b):
    return sum(x*y*w for x, y, w in zip(a, b, diag))

u = S.cancel(-ip(m21, m111)/ip(m111, m111))
print("U = m21 + u*m111; u =", S.factor(u))

# Expand Delta as an integer dictionary indexed by (y1,y2,y3,q) exponents.
delta = Counter({(0, 0, 0, 0): 1})
for i, j in permutations(range(3), 2):
    for h in (0, 1):
        nxt = delta.copy()
        for e, v in delta.items():
            f = list(e)
            f[i] += 1
            f[j] -= 1
            f[3] += h
            nxt[tuple(f)] -= v
        delta = Counter({e: v for e, v in nxt.items() if v})

@lru_cache(None)
def delta_at(e):
    return sum(delta[e + (h,)]*q**h for h in range(7))

orbit = tuple(permutations((2, 1, 0)))
one = ((1, 1, 1),)
def gram(A, B):
    return sum(delta_at(tuple(y-x for x, y in zip(a, b))) for a in A for b in B)

A, B, C = gram(orbit, orbit), gram(orbit, one), gram(one, one)
assert S.cancel(B + u*C) == 0
Z = S.factor(A + 2*u*B + u**2*C)
print("Z =", Z)
un, ud = map(poly, S.fraction(u))
zn, zd = map(poly, S.fraction(S.cancel(Z)))
den = poly((1-q)**3)*ud*zn

# Independent extraction using the six-variable Schur alternant at
# (y1,q*y1,y2,q*y2,y3,q*y3). Delta divided by its Vandermonde is
# 1 / (q^3*(1-q)^3*(y1*y2*y3)^5).
perms = [(p, (-1)**sum(p[i] > p[j] for i in range(6) for j in range(i+1, 6)))
         for p in permutations(range(6))]
def alternant_numerator(r):
    exps = (2*r+6, 2*r+5, r+4, r+2, 1, 0)
    accum = (Counter(), Counter())
    for p, sign in perms:
        a = [exps[i] for i in p]
        residual = sorted(a[i]+a[i+1]-(2*r+5) for i in (0, 2, 4))
        if residual == [0, 1, 2] or residual == [1, 1, 1]:
            accum[residual == [1, 1, 1]][sum(a[1::2])] += sign
    v, w = [poly(sum(c*q**h for h, c in d.items())) for d in accum]
    return v*ud + w*un

# Multiply dense ascending integer coefficients by [n]_q using a sliding sum.
def times_qint(a, n):
    b = []
    s = 0
    for i in range(len(a)+n-1):
        if i < len(a):
            s += a[i]
        if i >= n:
            s -= a[i-n]
        b.append(s)
    return b

total_pos = total_neg = total_zeros_within = 0
print("r | support | #negative | #internal zero | first three | last | reciprocal | unimodal")
for r in range(4, 21):
    mu = (2*r+2, 2*r+1, 2*r)
    T = 2*r+6
    brace = un*poly((1-q**T)*(1-q**(T-2))) - ud*poly((1-q**(T-1))**2)
    raw = poly(6*q**r*(1-q**2))*brace
    assert alternant_numerator(r) == poly(q**3)*raw

    a = [int(x) for x in reversed((raw*zd).all_coeffs())]
    for i, row in enumerate(mu):
        for j in range(1, row+1):
            arm = row-j
            leg = sum(w >= j for w in mu[i+1:])
            a = times_qint(a, arm+1+2*leg)

    numerator = S.Poly.from_list(a[::-1], q, domain=S.ZZ)
    N = numerator.exquo(den, auto=False)
    coeff = [int(x) for x in reversed(N.all_coeffs())]
    lo = next(i for i, x in enumerate(coeff) if x)
    hi = len(coeff)-1
    v = coeff[lo:]
    neg = sum(x < 0 for x in v)
    zeros = v.count(0)
    total_neg += neg
    total_zeros_within += zeros
    total_pos += len(v)-neg-zeros
    peak = v.index(max(v))
    unimodal = (all(x <= y for x, y in zip(v[:peak], v[1:peak+1])) and
                all(x >= y for x, y in zip(v[peak:], v[peak+1:])))
    print(r, (lo, hi), neg, zeros, v[:3], v[-1], v == v[::-1], unimodal)
    if neg:
        d = next(i for i, x in enumerate(coeff) if x < 0)
        print("CANDIDATE (mu,lambda,k,d,coefficient):",
              mu, (2*r+1, 2*r+1, r+1, r), 2, d, coeff[d])
print("Totals: positive, negative, internal zero =", total_pos, total_neg, total_zeros_within)
```
