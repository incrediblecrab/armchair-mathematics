```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

def rank(s):
    i, j, k = s
    return min(7, min(5, i+j) + k)

states = sorted(
    [s for s in product(range(4), repeat=3)
     if (sum(s[:2]) < 5 or s[:2] == (3, 3)) and rank(s) < 7]
    + [(3, 3, 3)], key=lambda s: (rank(s), s))
r = list(map(rank, states))
N = len(states)
xs = (0, -1, -2, -3)
basis_inv = sp.Matrix([[x**i * (1+x)**(6-2*i) for i in range(4)]
                       for x in xs]).inv()

def gamma(sizes):
    # Each entry sums over target flats of one type above a fixed source flat.
    Z = np.array([
        [prod(0 if u > v else 1 if v == 3 else comb(n-u, v-u)
              for n, u, v in zip(sizes, s, t)) for t in states]
        for s in states], dtype=object)
    mu = np.eye(N, dtype=object)
    for i in reversed(range(N-1)):
        mu[i] -= Z[i, i+1:] @ mu[i+1:]
    vals = []
    for x in xs:
        # chi^rev = mu^rev * zeta, followed by sign twist and reduction.
        mrev = np.array([[mu[i,j] * x**(r[j]-r[i]) if Z[i,j] else 0
                          for j in range(N)] for i in range(N)], dtype=object)
        kr = mrev @ Z
        h = [0]*(N-1) + [1]
        for i in reversed(range(N-1)):
            for j in range(i+1, N):
                if Z[i,j]:
                    q, rem = divmod((-1)**(r[j]-r[i])*kr[i,j], x-1)
                    assert rem == 0
                    h[i] += q*h[j]
        vals.append(h[0])
    g = basis_inv * sp.Matrix(vals)
    assert all(v.is_Integer for v in g)
    return tuple(map(int, g))

grid = {p: gamma(p) for p in product(range(4, 7), repeat=3)}
print("flat types by rank:", [r.count(i) for i in range(8)])
print("gamma(4,4,4), ascending:", grid[4,4,4])
print("grid, ordered by a <= b then c=4,5,6:")
for a in range(4,7):
    for b in range(a,7):
        print((a,b), [grid[a,b,c] for c in range(4,7)])
assert all(g == grid[b,a,c] for (a,b,c),g in grid.items())

# A=a-4, B=b-4, C=c-4. The basis below is twice the Lagrange
# basis on 0,1,2; hence G[i] is 8 times the actual gamma coefficient.
A,B,C = V = sp.symbols("A B C")
def basis(y):
    return [(y-1)*(y-2), -2*y*(y-2), y*(y-1)]
L = list(map(basis, V))
G = [sp.Poly(0, *V, domain=sp.ZZ) for _ in range(4)]
for (a,b,c),g in grid.items():
    term = sp.Poly(L[0][a-4]*L[1][b-4]*L[2][c-4], *V, domain=sp.ZZ)
    for i in range(4):
        G[i] += term*g[i]
p = (8,13,21)
assert tuple(g.eval(dict(zip(V, (n-4 for n in p)))) for g in G) == tuple(
    8*z for z in gamma(p))

d,c,b,a = G
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
def stats(P):
    v = P.coeffs()
    return (P.degree_list(), len(v), sum(t<0 for t in map(int,v)),
            min(v), max(v), P.coeff_monomial((0,0,0)))
print("stats = (degrees, nonzero count, negative count, min, max, constant)")
for i,P in enumerate(G):
    print("8 gamma", i, stats(P))
print("8^4 discriminant", stats(D))
print("unscaled discriminant at (4,4,4):", D.coeff_monomial((0,0,0))//8**4)

# Seek two common rational separators for all parameters, with a smaller
# sign certificate than the full discriminant expansion.
mons = list(product(range(3), repeat=3))
rows = [tuple(int(P.coeff_monomial(m)) for P in G) for m in mons]
seps = {}
for q in range(1,151):
    for p0 in range(1,8*q+1):
        if Fraction(p0,q).denominator != q:
            continue
        ev = [d0*q**3-c0*p0*q*q+b0*p0*p0*q-a0*p0**3
              for d0,c0,b0,a0 in rows]
        sign = -1 if max(ev) <= 0 and ev[0] < 0 else (
            1 if min(ev) >= 0 and ev[0] > 0 else 0)
        if sign < 0 and -1 not in seps:
            seps[-1] = Fraction(p0,q)
            print("uniform negative at t =", -seps[-1],
                  "scaled coeff range:", (min(ev),max(ev)))
        if sign > 0 and -1 in seps and Fraction(p0,q) > seps[-1]:
            seps[1] = Fraction(p0,q)
            print("uniform positive at t =", -seps[1],
                  "scaled coeff range:", (min(ev),max(ev)))
            break
    if 1 in seps:
        break

if min(D.coeffs()) >= 0 and D.coeff_monomial((0,0,0)) > 0:
    print("Exact isolation: no discriminant roots in C>=0 for ANY A,B>=0.")
else:
    # Isolate all roots on each selected unbounded c-ray; test an integer
    # from every complementary interval that can contain an integer.
    pairs = sorted(set(product([4,5,6,8,12,25,100,1000], repeat=2)))
    tested = with_roots = 0
    for av,bv in pairs:
        if av > bv:
            continue
        P = sp.Poly(D.as_expr().subs({A:av-4,B:bv-4}), C)
        isol = P.intervals(inf=0, eps=sp.Rational(1,100))
        with_roots += bool(isol)
        probes = {0}
        for (lo,hi),mult in isol:
            probes.update(range(max(0,int(lo)-1),int(hi)+3))
        tested += 1
        hits = [n for n in probes if P.eval(n)<0]
        if hits:
            cv = 4+min(hits)
            print("NEGATIVE DISCRIMINANT", (av,bv,cv), gamma((av,bv,cv)),
                  P.eval(cv-4)//8**4)
            break
    print("unbounded c-rays isolated:", tested, "with roots:", with_roots)
```
