```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod
import sympy as sp

x, y = sp.symbols("x y")
B = 341
assert prod(p-1 for p in (2, 3, 5, 7, 11)) > B
N = 210*B//48
phi = list(range(N+1))
for p in range(2, N+1):
    if phi[p] == p:
        for t in range(p, N+1, p):
            phi[t] -= phi[t]//p

indices = sorted((t for t in range(1, N+1) if phi[t] <= B),
                 key=lambda t: (phi[t], t))
P = {t: sp.Poly(sp.cyclotomic_poly(t, x, polys=True), x, domain=sp.ZZ)
     for t in indices}
v2 = {t: int(f.eval(2)) for t, f in P.items()}
v3 = {t: int(f.eval(3)) for t, f in P.items()}
groups = defaultdict(list)
for t in indices:
    if t > 1:
        groups[phi[t]].append(t)

def powrem(a, n, f):
    b = a**0
    while n:
        if n & 1:
            b = (b*a).rem(f)
        n //= 2
        if n:
            a = (a*a).rem(f)
    return b

def quintic_witness(G):
    for p in sp.primerange(3, 2000):
        g = sp.Poly.from_list(G.all_coeffs(), gens=y, modulus=p).monic()
        if g.degree() != 5:
            continue
        Y = sp.Poly(y, y, modulus=p)
        u = powrem(Y, int(p), g)
        if sp.gcd(g, u-Y).degree() != 0:
            continue
        h = u
        for _ in range(4):
            h = powrem(h, int(p), g)
        if h == Y:
            return int(p), tuple(int(z) % p for z in u.all_coeffs())
    raise ArithmeticError(f"No quintic irreducibility witness found for {G}")

# F(x) = x^5 G(x+1/x). A real root of G in (-2,2) gives an
# embedding where y^2-4 is negative, so adjoining x doubles the degree.
cheb = [sp.Poly(2, y), sp.Poly(y, y)]
while len(cheb) <= 5:
    cheb.append(sp.Poly(y, y)*cheb[-1] - cheb[-2])

pairs = 0
rows = []
for D, ts in sorted(groups.items()):
    for n, m in combinations(ts, 2):
        pairs += 1
        if D < 10:
            continue
        a, b = v2[n]+v2[m], v3[n]+v3[m]
        eligible = [j for j in indices
                    if phi[j] <= D and a % v2[j] == b % v3[j] == 0]
        # Bound the removable degree including multiplicities. At x=3
        # every cyclotomic value is >=2, including Phi_1(3).
        upper = 0
        for j in eligible:
            z = b
            while z % v3[j] == 0:
                upper += phi[j]
                z //= v3[j]
        if D-upper > 10:
            continue
        S = T = P[n]+P[m]
        C = sp.Poly(1, x, domain=sp.ZZ)
        removed = []
        for j in eligible:
            e = 0
            while T.degree() >= phi[j]:
                q, r = T.div(P[j], auto=False)
                if not r.is_zero:
                    break
                T = q
                C *= P[j]
                e += 1
            if e:
                removed.append((j, e))
        assert C*T == S
        if T.degree() != 10:
            continue
        content, F = T.primitive()
        cs = tuple(map(int, F.all_coeffs()))
        assert cs == cs[::-1] and not F.is_cyclotomic
        G = sp.Poly(cs[5], y, domain=sp.ZZ)
        for k in range(1, 6):
            G += cs[5-k]*cheb[k]
        assert sp.expand(x**5*G.as_expr().subs(y, x+1/x)) == F.as_expr()
        endpoints = (int(G.eval(-2)), int(G.eval(2)))
        assert endpoints[0] < 0 < endpoints[1]
        p, residue = quintic_witness(G)
        rows.append((D, n, m, int(content), removed, cs,
                     tuple(map(int, G.all_coeffs())), endpoints, p, residue))

assert pairs == 3398 and len(rows) == 4
assert all(row[3] == 1 and row[5][0] == 2 for row in rows)
print("D<342: pairs, degree-10 remainders, monic integral remainders:",
      pairs, len(rows), sum(row[5][0] == 1 for row in rows))
print("Rows: D,n,m,content,removed (index,multiplicity),F descending,"
      " G descending,(G(-2),G(2)),p,y^p mod G descending mod p")
for row in rows:
    print(row)

halves = [(1,-1,0,0,0,1), (1,-1,0,1,0,0), (1,0,1,-1,0,-1),
          (1,0,1,1,0,1), (1,1,0,-1,0,0), (1,1,0,0,0,-1)]
from math import comb
for half, (q, j) in zip(halves, [(32,3),(32,2),(64,2),(64,2),(32,2),(32,3)]):
    a = half + half[-2::-1]
    k = 1
    while k < q:
        h = tuple((-1)**i*(a[i]**2 + 2*sum(
            (-1)**v*a[i-v]*a[i+v] for v in range(1,i+1))) for i in range(6))
        a = h + h[-2::-1]
        k *= 2
    z, c = abs(a[j]), comb(10,j)
    assert z**5 >= c**5 * 2**q
    print("M^5 >= 2 certificate: half, q, j, |Graeffe coefficient|, binomial:",
          half, q, j, z, c)

assert prod(p-1 for p in (2,3,5,7,11,13,17)) == 92160
assert prod(p-1 for p in (2,3,5,7,11,13,17,19)) > 101**3
assert 33**3 - 33*25**2 - 25**3 < 0 and 33**5 > 4*25**5
print("Large-D primorial handoffs and Smyth comparison verified.")
```
