```python
from itertools import product
from math import gcd, lcm
from collections import Counter
import sympy as S

t = S.symbols("t")
orders = (1, 2, 3, 4, 6, 12)
phi = {q: int(S.totient(q)) for q in orders}
D = {q: S.Poly(1-t if q == 1 else S.cyclotomic_poly(q, t), t, domain=S.ZZ)
     for q in orders}
one = S.Poly(1, t, domain=S.ZZ)
def determinant(a):
    p = one
    for q, n in a.items():
        p *= D[q]**n
    return p

def power_type(a, k):
    b = Counter()
    for q, n in a.items():
        u = q // gcd(q, k)
        b[u] += n * (phi[q] // phi[u])
    return +b

def lower(a, d, q):
    if q == 1:
        return 1, "degree-one generation and nonzero top"
    b = power_type(a, d//q)
    p = determinant(b)
    if not b[1]:
        return int(p.nth(3)), "zero slice"
    if b[1] == 1:
        vals = {}
        for ell in S.divisors(q):
            quotient, rem = p.div(S.Poly(1-t**ell, t, domain=S.ZZ))
            if rem.is_zero:
                vals[ell] = int((quotient * S.Poly(1+t**ell,t)).nth(3))
        # The two slice rays are antipodal under the original generator
        # because its fixed space is assumed zero.
        return min(vals.values()), str(vals)
    if not (b[6] or b[12]):
        return 0, "nonnegative moving cyclotomics in half-open slice"
    # The only higher-dimensional mixed-order slice in this screen.
    assert q == 6 and b == Counter({1:3, 6:2}), (a,d,q,b)
    # No nontrivial ray cycle can occur. The fixed 3-fan is antipodal;
    # if it has R rays its h-vector is (1,R-3,R-3,1), with R >= 6.
    R = S.symbols("R")
    c = S.expand((1+(R-3)*t+(R-3)*t**2+t**3)*D[6].as_expr()**2).coeff(t,3)
    assert c == R-4
    return int(c.subs(R,6)), str(c)

stats = {}
for mults in product(*(range(1+7//phi[q]) for q in orders[1:])):
    a = Counter({q:n for q,n in zip(orders[1:],mults) if n})
    if sum(phi[q]*n for q,n in a.items()) != 7:
        continue
    d = lcm(*a)
    qs = list(S.divisors(d))
    bounds = {q:lower(a,d,q) for q in qs}
    total = sum(phi[q]*bounds[q][0] for q in qs)
    name = " ".join(f"{q}^{n}" for q,n in sorted(a.items()))
    stats.setdefault(d,[]).append((total,name))
    if any(v < 0 for v,_ in bounds.values()) or total <= 0:
        print("type", name, "image", d, "bounds", {q:v for q,(v,_) in bounds.items()},
              "weighted", total)
        print("  slices", {q:s for q,(_,s) in bounds.items() if q in (3,6)})
for d, rows in sorted(stats.items()):
    print("image",d,"types",len(rows),"minimum weighted lower bound",min(rows),
          "unresolved",sum(v<=0 for v,_ in rows))
```
