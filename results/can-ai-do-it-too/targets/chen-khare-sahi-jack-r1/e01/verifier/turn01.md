```python
from collections import Counter
from itertools import product
from math import factorial, prod
import sympy as S

n = 5
lam, mu = (3, 2), (3, 1, 1)

def partitions(d, cap):
    if d == 0:
        yield ()
    for k in range(1, min(cap, d) + 1):
        for tail in partitions(d-k, k):
            yield (k,) + tail

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k]) for k in range(1, n+1))

assert dominates(lam, mu)
R = {d: sorted(partitions(d, d)) for d in range(1, 6)}

def power_column(rho):
    counts = Counter()
    for assignment in product(range(n), repeat=len(rho)):
        exps = [0]*n
        for r, i in zip(rho, assignment):
            exps[i] += r
        counts[tuple(exps)] += 1
    return S.Matrix([counts[nu + (0,)*(n-len(nu))] for nu in R[sum(rho)]])

B = {d: S.Matrix.hstack(*(power_column(r) for r in R[d])) for d in R}

def jacks(d, tau):
    rs = R[d]
    z = lambda r: prod(k**m * factorial(m) for k, m in Counter(r).items())
    W = S.diag(*(z(r) * S.Rational(1, tau)**len(r) for r in rs))
    monomials = B[d].inv()
    orth = {}
    for i, nu in enumerate(rs):
        v = monomials[:, i]
        for w in orth.values():
            v -= w * (w.dot(W*v) / w.dot(W*w))
        m = B[d]*v
        assert m[i] == 1 and all(not c or dominates(nu, r) for r, c in zip(rs, m))
        assert all(w.dot(W*v) == 0 for w in orth.values())
        orth[nu] = v
    return orth

# Newton's identities with e_0,...,e_5 all mapped to 1.
p = {}
for k in range(1, 6):
    p[k] = (-1)**(k-1) * (k - sum((-1)**(j-1)*p[j] for j in range(1, k)))

# Return f(1^5), phi(f), and the coefficients of 1,t in f(1,t,0,0,0).
def stats(d, v):
    rs = R[d]
    return (sum(c*n**len(r) for r, c in zip(rs, v)),
            sum(c*prod(p[k] for k in r) for r, c in zip(rs, v)),
            sum(v), sum(c*r.count(1) for r, c in zip(rs, v)))

def normalize(t):
    return tuple(a/t[0] for a in t)

def sub(t, u):
    return tuple(a-b for a, b in zip(t, u))

def mul(t, u):
    e, h, a, b = t
    f, j, c, d = u
    return (e*f, h*j, a*c, a*d+b*c)

J = jacks(5, S.Rational(3, 2))
target = []
for nu in (lam, mu):
    raw = stats(5, J[nu])
    target.append(normalize(raw))
    print(nu, "P(ones), phi(P), phi(normalized):", raw[0], raw[1], target[-1][1])
    print("monomial coefficients:", dict(zip(R[5], B[5]*J[nu])))
F = sub(*target)
print("F statistics:", F)

# All positive-degree Schur generators that can occur in degree five.
gens = []
for d in R:
    T = {nu: normalize(stats(d, v)) for nu, v in jacks(d, 1).items()}
    gens.extend((d, t) for t in T.values())
    gens.extend((d, sub(t, u)) for nu, t in T.items() for eta, u in T.items()
                if nu != eta and dominates(nu, eta))

def products(left, start, t):
    if not left:
        yield t
        return
    for i in range(start, len(gens)):
        d, u = gens[i]
        if d > left:
            break
        yield from products(left-d, i, mul(t, u))

rows = list(products(5, 0, (1, 1, 1, 0)))
# Construct a linear separator valid even on products with multiple differences.
c41 = max([0] + [S.ceiling((h-e)/b) for e,h,a,b in rows if a == 0 and b > 0])
c5 = max([0] + [S.ceiling((h-e-c41*b)/a) for e,h,a,b in rows if a > 0])
def L(t):
    e,h,a,b = t
    return e-h+c5*a+c41*b

values = [L(t) for t in rows]
print("weights for [m5], [m41]:", c5, c41)
print("degree-five products, minimum L, L(F):", len(values), min(values), L(F))
assert min(values) >= 0 and L(F) < 0
```
