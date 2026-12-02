```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
import sympy as s
from sympy.polys.galoistools import gf_sqf_list, gf_ddf_zassenhaus

X, Z = s.symbols("X Z")
start = monotonic()
# phi(n)^2 >= n/2, by the prime-power product formula.
bases = [n for n in range(2, 289) if s.totient(n) <= 12]
C = {n: [(i[0], int(c)) for i, c in
         s.Poly(s.cyclotomic_poly(n, X), X).terms()] for n in bases}
pairs = [(3, 5)] + [ab for ab in combinations(bases, 2) if ab != (3, 5)]

def family(a, b):
    da, db = C[a][0][0], C[b][0][0]
    g = gcd(da, db)
    u, v = db // g, da // g
    D = defaultdict(int)  # coefficients of P(X,Y)
    for i, ci in C[a]:
        for j, cj in C[b]:
            D[i+j, u*i] += ci*cj
            D[i+j, v*j] += ci*cj
    rs = [r for r in range(6) if gcd((1+u*r)*(1+v*r), 6) == 1]
    assert all(r % 2 == 0 for r in rs)
    return {ij: c for ij, c in D.items() if c}, rs

def image(D, d, k, ell):
    # Descending coefficients of F(X,k), F(X,Z)=P(X,Z^6).
    f = [0]*(d+1)
    w = pow(k, 6, ell)
    powers = {j: pow(w, j, ell) for _, j in D}
    for (i, j), c in D.items():
        f[d-i] += c*powers[j]
    return [c % ell for c in f]

def degree_sieve(D, d):
    # F(0,Z)=2, so every nonconstant factor has positive X-degree.
    # A full-degree image preserves every such degree, including multiplicity.
    possible = (1 << (d//2+1)) - 2
    certificate = []
    for ell in s.primerange(29, 160):
        for k in (2, 3):
            f = image(D, d, k, ell)
            if not f[0]:
                continue
            degrees = []
            for sf, mult in gf_sqf_list(f, ell, s.ZZ)[1]:
                for group, deg in gf_ddf_zassenhaus(sf, ell, s.ZZ):
                    degrees.extend([deg] * (mult*((len(group)-1)//deg)))
            assert sum(degrees) == d
            sums = 1
            for j in degrees:
                sums |= sums << j
            if possible & sums != possible:
                certificate.append((ell, k, sorted(degrees)))
                possible &= sums
            if not possible:
                return [], certificate
    return [i for i in range(1, d//2+1) if possible >> i & 1], certificate

def value(f, c, ell):
    y = 0
    for z in f:
        y = (y*c+z) % ell
    return y

def cube_witness(D, d):
    # A simple noncube root modulo ell lifts to Q_ell even if Z is
    # chosen transcendental in k+ell*Z_ell. Thus the generic root of
    # irreducible F is not a cube in Q(Z)[X]/(F).
    for ell in s.primerange(7, 260):
        if ell % 3 != 1:
            continue
        noncubes = [c for c in range(1, ell)
                    if pow(c, (ell-1)//3, ell) != 1]
        seen = set()
        for k in range(1, ell):
            w = pow(k, 6, ell)
            if w in seen:
                continue
            seen.add(w)
            f = image(D, d, k, ell)
            df = [(d-i)*v % ell for i, v in enumerate(f[:-1])]
            for c in noncubes:
                if value(f, c, ell) == 0 and value(df, c, ell):
                    return ell, k, c
    return None

D, rs = family(3, 5)
F = s.Poly.from_dict({(i, 6*j): c for (i,j), c in D.items()}, (X,Z))
unit, fac = F.factor_list()
assert s.prod(f**e for f,e in fac)*unit == F
print("starter (3,5): residues, content, (bidegrees,multiplicity):",
      rs, unit, [(f.degree_list(), e) for f,e in fac])
S = s.Poly(s.cyclotomic_poly(39, X) + s.cyclotomic_poly(35, X), X)
unit, fac = S.factor_list()
print("starter t=6, p=13, q=7, indices (39,35):",
      unit, [(str(f.as_expr()), e, bool(f.is_cyclotomic)) for f,e in fac])

# If F is irreducible and its generic root is not a cube, F(T^3,U)
# is irreducible by the tower law. For every admissible r, the injective
# Laurent substitution X=T^3, Z=U*T^(-r/2) sends P(X,X^r Z^6) to
# that very polynomial. Nonmonomial factors stay nonmonomial.
certified = Counter()
pending = []
max_witness_prime = 0
done = 0
for a, b in pairs:
    if monotonic()-start > 245:
        break
    D, rs = family(a, b)
    d = max(i for i,j in D)
    content = gcd(*D.values())
    remaining, cert = degree_sieve(D, d)
    if (a,b) == (3,5):
        print("starter modular certificate (ell,k,degree partition):", cert)
    if remaining:
        pending.append((a, b, rs, remaining))
    else:
        certified[content] += 1  # r=0
        if len(rs) > 1:
            witness = cube_witness(D, d)
            if witness is None:
                pending.append((a, b, rs[1:], "no cube witness"))
            else:
                max_witness_prime = max(max_witness_prime, witness[0])
                certified[content] += len(rs)-1
    done += 1

print("bases:", bases)
print("families processed/total:", done, len(pairs),
      "total admissible classes:", sum(len(family(*ab)[1]) for ab in pairs))
print("classes proved content times one irreducible, multiplicity one:",
      dict(certified), "by content; largest cube-witness prime:", max_witness_prime)
print("unresolved (a,b,residues,possible smaller X-degrees at r=0 or reason):", pending)
print("unprocessed families:", pairs[done:])
```
