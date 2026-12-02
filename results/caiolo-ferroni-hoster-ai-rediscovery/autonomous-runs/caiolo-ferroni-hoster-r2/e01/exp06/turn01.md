```python
from functools import cache
from math import comb
import sympy as sp

q = sp.Symbol("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, 0*Q

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

@cache
def lower(r, w, s, d):
    terms = []
    for j in range(min(s, d)+1):
        for k in range(min(w-s, d-j)+1):
            l = d-j-k
            if l > r-w or (l == 0 and k != 0):
                continue
            i = j+k
            n = (gaussian(s, j) * gaussian(w-s, k) * gaussian(r-w, l)
                 * Q**((s-j)*k + (w-i)*l))
            terms.append(((d, i, j), n))
    return terms

@cache
def flag(r, w, s, mask):
    if not mask:
        return one
    d = mask.bit_length()
    rest = mask ^ (1 << (d-1))
    return sum((n * flag(*child, rest)
                for child, n in lower(r, w, s, d)), zero)

def gamma(w, s):
    beta = [flag(7, w, s, m) for m in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for m in range(64):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [zero]*4
    for m in range(32):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[63 ^ m]
    return g

# Independent symbolic check directly from Definitions 2.4, 2.8, 3.1.
# A=zeta^sgn, B=(zeta^rev)^sgn, K=B^{-1}A, bar(K)=(K-xI)/(x-1).
# Hence H*=C^{-1}B, where C=(A-xB)/(1-x) has entries (-1)^k*(1+...+x^k).
@cache
def incidence(r, w, s):
    if r == 0:
        return (one,), (one,)
    f, correction = [zero]*(r+1), [zero]*(r+1)
    for d in range(r):
        total = [zero]*(d+1)
        for child, n in lower(r, w, s, d):
            for h, a in enumerate(incidence(*child)[0]):
                total[h] += n*a
        k = r-d
        for h, a in enumerate(total):
            v = (-1)**k * a
            for b in range(k+1):
                f[h+b] -= v
            correction[h+k] += v
    return tuple(f), tuple(a+b for a,b in zip(f, correction))

def positive_on_field_range(p):
    return p.eval(2) > 0 and all(c >= 0 for c in p.shift(2).all_coeffs())

print("w s | gamma(2), constant first | deg_q(D), LC(D) | "
      "min coefficient of D(2+t) | all four gamma positive on [2,infinity) by shift",
      flush=True)
for w in range(2, 7):
    for s in range(1, w):
        g = gamma(w, s)
        expected = [zero]*8
        for i, a in enumerate(g):
            for j in range(7-2*i):
                expected[i+j] += comb(6-2*i, j)*a
        assert tuple(expected) == incidence(7, w, s)[1], (w, s)

        d, c, b, a = g
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
        print(w, s, "|", tuple(p.eval(2) for p in g), "|", D.degree(), D.LC(),
              "|", min(D.shift(2).all_coeffs()), "|",
              all(positive_on_field_range(p) for p in g), flush=True)
        for name, p in [("discriminant", D), ("cubic leading coefficient", a)]:
            if not positive_on_field_range(p):
                if p.is_zero:
                    print(name, "identically zero", flush=True)
                else:
                    print(name, "value at 2:", p.eval(2), "isolated roots on [2,infinity):",
                          p.intervals(inf=2, eps=sp.Rational(1, 100000)), flush=True)
```
