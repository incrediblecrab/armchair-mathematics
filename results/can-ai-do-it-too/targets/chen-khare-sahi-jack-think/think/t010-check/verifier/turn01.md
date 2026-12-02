```python
from collections import Counter
from itertools import accumulate
from math import factorial, prod, lcm
import sympy as s

n = 5
lam, mu = (3, 2), (3, 1, 1)

def partitions(d, cap):
    if d == 0:
        yield ()
    for k in range(min(d, cap), 0, -1):
        for tail in partitions(d-k, k):
            yield (k,) + tail

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k]) for k in range(1, n+1))

def power_column(rho, parts):
    # Coefficient of each orbit representative in the ordinary expansion of p_rho.
    terms = {(0,)*n: 1}
    for r in rho:
        nxt = Counter()
        for e, c in terms.items():
            for i in range(n):
                nxt[e[:i] + (e[i]+r,) + e[i+1:]] += c
        terms = nxt
    return s.Matrix([terms.get(a + (0,)*(n-len(a)), 0) for a in parts])

def z(a):
    return prod(r**k * factorial(k) for r, k in Counter(a).items())

def jacks(parts, T, alpha):
    G = s.diag(*(z(a)*alpha**len(a) for a in parts))
    M = T.inv()
    J = {}
    for i, a in enumerate(parts):  # increasing lex extends increasing dominance
        v = M[:, i]
        for q in J.values():
            v = v - q * ((q.T*G*v)[0] / (q.T*G*q)[0])
        m = T*v
        assert m[i] == 1 and all(c == 0 or dominates(a, b) for b, c in zip(parts, m))
        assert all((q.T*G*v)[0] == 0 for q in J.values())
        J[a] = v
    return J

assert dominates(lam, mu)
factors = []
for d in range(1, 6):
    parts = sorted(partitions(d, d))
    T = s.Matrix.hstack(*(power_column(a, parts) for a in parts))
    at1 = s.Matrix([[n**len(a) for a in parts]])
    L = s.Matrix([[(-1)**(d-len(a)) for a in parts]])
    S = jacks(parts, T, s.Integer(1))
    normalized_L = {}
    for a, v in S.items():
        norm = (at1*v)[0]
        assert norm > 0
        normalized_L[a] = (L*v)[0]/norm
        factors.append((d, a[0], 0, normalized_L[a]))
    for a in parts:
        for b in parts:
            if a != b and dominates(a, b):
                factors.append((d, a[0], 1, normalized_L[a]-normalized_L[b]))

    if d == 5:
        J = jacks(parts, T, s.Rational(3, 4))
        norms = [(at1*J[a])[0] for a in (lam, mu)]
        f = J[lam]/norms[0] - J[mu]/norms[1]
        m = T*f
        denom = lcm(*(int(c.q) for c in m))
        print("prefix sums:", list(accumulate(lam+(0,)*3)), list(accumulate(mu+(0,)*2)))
        print("Jack normalizations:", norms)
        print("monomial order:", parts[::-1])
        print("F numerators, denominator:", list(denom*m)[::-1], denom)
        print("L on monomials:", list(L*T.inv())[::-1])
        print("F(ones), L(F):", (at1*f)[0], (L*f)[0])
        width = max(a[0] for a, c in zip(parts, m) if c)

# Enumerate unordered products, with repetition, of all nonconstant generators.
# Positive lex-leading coefficients imply widths add and the maximum cannot cancel.
face = []
def visit(start, remaining, w, ndiff, value):
    if remaining == 0:
        if w <= width and ndiff:
            face.append((ndiff, value))
        return
    for i in range(start, len(factors)):
        d, lead_width, diff, v = factors[i]
        if d > remaining:
            break
        visit(i, remaining-d, w+lead_width, ndiff+diff, value*v)

visit(0, 5, 0, 0, s.Integer(1))
print("width:", width, "admissible products:", len(face),
      "difference counts:", sorted({k for k, v in face}),
      "maximum L on them:", max(v for k, v in face))
```
