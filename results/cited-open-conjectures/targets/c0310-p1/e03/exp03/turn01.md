```python
from math import factorial, prod
from fractions import Fraction
from sympy import Matrix
import sys
sys.set_int_max_str_digits(0)

ONE = (1, 0, 0, 0, 0)

def entry(n, b, s):
    v = list(ONE)
    for h in range(1, n + 1):
        c = (n + 1 - h) * b + h * s
        for k in range(4, 0, -1):
            v[k] = c * v[k] + h * v[k - 1]
        v[0] *= c
    return tuple(v)

def neg(v):
    return tuple(-x for x in v)

def dot(row, col):
    t0 = t1 = t2 = t3 = t4 = 0
    for (a,b,c,d,e), (v,w,x,y,z) in zip(row, col):
        t0 += a*v
        t1 += a*w + b*v
        t2 += a*x + b*w + c*v
        t3 += a*y + b*x + c*w + d*v
        t4 += a*z + b*y + c*x + d*w + e*v
    return (t0,t1,t2,t3,t4)

def det_jet(A):
    # Berkowitz recursion on trailing principal blocks; no pivot divisions.
    n = len(A)
    p = [ONE]
    for i in reversed(range(n)):
        rows = [row[i+1:] for row in A[i+1:]]
        v = [row[i] for row in A[i+1:]]
        q = [ONE, neg(A[i][i])]
        for k in range(len(rows)):
            q.append(neg(dot(A[i][i+1:], v)))
            if k + 1 < len(rows):
                v = [dot(row, v) for row in rows]
        p = [dot((q[k-j] for j in range(min(k+1, len(p)))), p)
             for k in range(len(q))]
    return neg(p[-1]) if n % 2 else p[-1]

def sign(x):
    return (x > 0) - (x < 0)

def ratio_interval(num, den):
    # Returns (m,e) certifying m*10^e <= num/den < (m+1)*10^e.
    if num == 0:
        return "zero"
    if den == 0:
        return "infinite"
    e = len(str(num)) - len(str(den))
    if num * 10**max(-e, 0) < den * 10**max(e, 0):
        e -= 1
    e -= 3
    return (num * 10**max(-e, 0) // (den * 10**max(e, 0)), e)

hits, ties, ratios = [], [], []
base = 1009
mod = base**5
print("Each (m,e) encloses |G^u(-1)/G^u(1)| in [m*10^e,(m+1)*10^e); orders 0..4.")
for r in (7, 11, 15):
    I = [t + t//2 for t in range(r)]
    for d in (31, 61, 97):
        b = d - 1
        J = [b-i for i in reversed(I)]
        ns = {i+j for i in I for j in J}
        assert sum(I) + sum(J) == r*b and min(J) >= 0
        derivatives = {}
        for s in (-1, 1):
            entries = {n: entry(n, b, s) for n in ns}
            assert {n for n in ns if entries[n][0] == 0} == ({b} if s == -1 else set())
            jet = det_jet([[entries[i+j] for j in J] for i in I])
            # Independent integer determinant at s+base checks the truncated calculation.
            ev = {n: prod((n+1-h)*b + h*(s+base) for h in range(1,n+1)) % mod
                  for n in ns}
            check = int(Matrix([[ev[i+j] for j in J] for i in I]).det(method="bareiss"))
            assert (check - sum(v*base**k for k,v in enumerate(jet))) % mod == 0
            derivatives[s] = [factorial(k)*v for k,v in enumerate(jet)]

        bounds = []
        for u, (plus, minus) in enumerate(zip(derivatives[1], derivatives[-1])):
            if plus < abs(minus):
                hits.append((r,d,u,sign(plus+minus),sign(plus-minus)))
            elif plus == abs(minus):
                ties.append((r,d,u))
            if plus > 0:
                ratios.append((Fraction(abs(minus), plus), (r,d,u)))
            bounds.append(ratio_interval(abs(minus), abs(plus)))
        print((r,d), "signs at +1", list(map(sign, derivatives[1])),
              "signs at -1", list(map(sign, derivatives[-1])), "bounds", bounds, flush=True)

print("violations (r,d,u,sign(even sum),sign(odd sum)):", hits, "equalities:", ties)
if ratios:
    value, case = max(ratios)
    print("largest ratio among positive denominators:", case,
          ratio_interval(value.numerator, value.denominator))
    if len(str(value.numerator)) + len(str(value.denominator)) <= 1500:
        print("exact reduced ratio:", value)
```
