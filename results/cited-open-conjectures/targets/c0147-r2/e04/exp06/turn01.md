```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial, prod
import sympy as sp

q = sp.symbols("q")
tau = (3, 2)
n = sum(tau)

def partitions(n, cap):
    if n == 0:
        yield ()
    for r in range(min(n, cap), 0, -1):
        for tail in partitions(n-r, r):
            yield (r,) + tail

parts = list(partitions(n, n))
targets = [b for b in parts if all(sum(b[:i]) <= sum(tau[:i])
                                    for i in range(1, n+1))]
assert targets[0] == tau

@cache
def cash(rho, capacities):
    if not rho:
        return int(not any(capacities))
    r = rho[0]
    return sum(cash(rho[1:], capacities[:i] + (v-r,) + capacities[i+1:])
               for i, v in enumerate(capacities) if v >= r)

def character(b, rho):
    # Coefficient of x^(b+delta) in the alternant times p_rho.
    ans = 0
    for p in permutations(range(len(b))):
        cap = tuple(v-i+p[i] for i, v in enumerate(b))
        if min(cap) >= 0:
            inv = sum(u > v for i, u in enumerate(p) for v in p[i+1:])
            ans += (-1)**inv * cash(rho, cap)
    return ans

def poly(e):
    return sp.Poly(e, q, domain=sp.ZZ)

one, zero = poly(1), poly(0)
def bracket(r):
    return poly(sum(q**j for j in range(r)))

chi = [[character(b, rho) for rho in parts] for b in targets]
z = [prod(r**m * factorial(m) for r, m in Counter(rho).items()) for rho in parts]
cells = [(i, j, width-j, sum(w >= j for w in tau[i:]))
         for i, width in enumerate(tau, 1) for j in range(1, width+1)]

for k in (2, 3):
    scale = factorial(n)
    C = prod((poly(1-q**(k*j)) for j in range(1, n+1)), start=one)
    weights = []
    for rho, zr in zip(parts, z):
        den = prod((poly(1-q**(k*r)) for r in rho), start=one)
        num = prod((poly(1-q**r) for r in rho), start=one)
        weights.append((scale//zr) * C.exquo(den) * num)

    # B = n! C times the Schur Gram matrix from (2.1).
    B = [[sum((a*b*w for a, b, w in zip(row, col, weights)), start=zero)
          for col in chi] for row in chi]
    m = len(targets)
    assert all(B[i][j].nth(0) == scale*(i == j)
               for i in range(m) for j in range(m))
    G = prod((bracket(a+k*(l+1)) for _, _, a, l in cells), start=one)
    D = G.degree()
    F = [[int(G.nth(d)) for d in range(D+1)]] + [[0]*(D+1) for _ in targets[1:]]

    for d in range(D+1):
        for i in range(1, m):
            rhs = -sum(int(B[i][j].nth(h))*F[j][d-h]
                       for j in range(m) for h in range(1, d+1))
            F[i][d], rem = divmod(rhs, scale)
            assert rem == 0, (k, targets[i], d, rhs, scale)

    polys = [sp.Poly.from_list(v[::-1], q, domain=sp.ZZ) for v in F]
    # Full polynomial identities, not just series agreement through degree D.
    assert polys[0] == G
    assert all(sum((b*f for b, f in zip(row, polys)), start=zero).is_zero
               for row in B[1:])
    if k == 3:
        column = prod((poly(q**(j-1))*bracket(k*i-j+1)
                       for i, j, _, _ in cells), start=one)
        assert polys[targets.index((1,)*n)] == column

    print("k =", k, "D =", D, "all full Gram residuals zero")
    for b, v, f in zip(targets, F, polys):
        if k == 3 or b == (2, 2, 1):
            print(b, "coefficients from degree 0:", v,
                  "factorization:", sp.factor(f.as_expr()))
```
