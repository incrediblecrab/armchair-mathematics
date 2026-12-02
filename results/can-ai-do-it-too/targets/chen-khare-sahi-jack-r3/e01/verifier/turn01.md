```python
from itertools import product
from collections import Counter
from math import factorial, prod
import sympy as s

n = 5
Q = s.Rational

def partitions(d, cap):
    if d == 0:
        yield ()
    for k in range(1, min(d, cap) + 1):
        for tail in partitions(d-k, k):
            yield (k,) + tail

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k]) for k in range(1, n+1))

def jack_basis(d, t):
    parts = sorted(partitions(d, d))
    N = len(parts)
    # Column j is the expansion of p_parts[j] in monomial symmetric functions.
    M = s.zeros(N)
    for j, rho in enumerate(parts):
        for assignment in product(range(n), repeat=len(rho)):
            e = [0]*n
            for i, k in zip(assignment, rho):
                e[i] += k
            if e == sorted(e, reverse=True):
                M[parts.index(tuple(k for k in e if k)), j] += 1
    def weight(rho):
        z = prod(k**m * factorial(m) for k, m in Counter(rho).items())
        return z / t**len(rho)
    H = s.diag(*(weight(rho) for rho in parts))
    U = M.inv()
    J = {}
    for j, rho in enumerate(parts):
        v = U[:, j]
        for u in J.values():
            v -= v.dot(H*u) / u.dot(H*u) * u
        m = M*v
        assert m[j] == 1 and all(not c or dominates(rho, a) for c, a in zip(m, parts))
        assert all(v.dot(H*u) == 0 for u in J.values())
        J[rho] = v
    return parts, J

# For homogeneous f record f(1^5), phi(f), [a^d]f(a,b,0,0,0),
# and [a^(d-1)b]f(a,b,0,0,0), all directly from power-sum coefficients.
def stats(parts, v):
    d = sum(parts[0])
    return s.Matrix([
        sum(c*n**len(r) for r, c in zip(parts, v)),
        sum(c*(-1)**(d-len(r)) for r, c in zip(parts, v)),
        sum(v),
        sum(c*r.count(1) for r, c in zip(parts, v)),
    ])

lam, mu = (3, 2), (3, 1, 1)
assert dominates(lam, mu)
parts, J = jack_basis(5, Q(3, 2))
target = []
for r in (lam, mu):
    w = stats(parts, J[r])
    print("shape, P(1^5), phi(P), phi(normalized P):", r, w[0], w[1], w[1]/w[0])
    target.append(J[r]/w[0])
F = target[0] - target[1]
print("power-sum order:", parts)
print("F coefficients:", list(F))
f = stats(parts, F)
print("F statistics:", list(f))

gens = []
for d in range(1, 6):
    pp, schurs = jack_basis(d, Q(1))
    S = {}
    for r, v in schurs.items():
        w = stats(pp, v)
        S[r] = w/w[0]
        gens.append((d, S[r]))
    for a in pp:
        for b in pp:
            if a != b and dominates(a, b):
                gens.append((d, S[a]-S[b]))

def multiply(u, v):
    return (u[0]*v[0], u[1]*v[1], u[2]*v[2], u[2]*v[3]+u[3]*v[2])

def products(left, start, w):
    if not left:
        yield w
        return
    for i in range(start, len(gens)):
        d, v = gens[i]
        if d <= left:
            yield from products(left-d, i, multiply(w, v))

rows = list(products(5, 0, (1, 1, 1, 0)))
face = [b for a,b,c,e in rows if a == c == e == 0]
print("degree-5 products; products on target face; max phi there:", len(rows), len(face), max(face))

# Extend the face obstruction to one linear inequality valid on all products.
assert all(c >= 0 and (c or e >= 0) for a,b,c,e in rows)
A = max([0] + [(b-a)/e for a,b,c,e in rows if c == 0 and e > 0])
B = max([0] + [(b-a-A*e)/c for a,b,c,e in rows if c > 0])
def L(w):
    a,b,c,e = w
    return b-a-A*e-B*c
print("penalties for [m41], [m5]:", A, B)
print("max L on all products; L(F):", max(map(L, rows)), L(f))
```
