```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import gcd, lcm
import sympy as S

t = S.symbols("t")
orders = (1, 2, 3, 4, 6, 12)
phi = {q: int(S.totient(q)) for q in orders}
D = {q: S.Poly(1-t if q == 1 else S.cyclotomic_poly(q,t), t, domain=S.ZZ)
     for q in orders}
one = S.Poly(1,t,domain=S.ZZ)

def name(a):
    return " ".join(f"{q}^{a[q]}" for q in orders if a[q])
def det(a):
    p = one
    for q,n in a.items():
        p *= D[q]**n
    return p
def powtype(a,k):
    b = Counter()
    for q,n in a.items():
        j = q//gcd(q,k)
        b[j] += n*(phi[q]//phi[j])
    return b
def carriers(b,q):
    # A full-dimensional cone of the fixed slice has exactly b[1]
    # ray cycles in its carrier. Each cycle itself spans a stable face.
    for ls in combinations_with_replacement(S.divisors(q),b[1]):
        if sum(ls)>7:
            continue
        required = Counter(j for ell in ls for j in S.divisors(ell))
        if required <= b:
            yield ls

counts = Counter()
exceptions = []
for ns in product(*(range(1+7//phi[q]) for q in orders)):
    a = Counter({q:n for q,n in zip(orders,ns) if n})
    if sum(phi[q]*n for q,n in a.items()) != 7:
        continue
    d = lcm(*a)
    if a[1]:
        C = list(carriers(a,d))
        assert C
        big = [ls for ls in C if min(ls)>4]
        counts[d, "fixed"] += 1
        if big:
            assert big == [(6,)] and d == 6
            # If no stable small cone exists, each of the two fixed
            # half-lines has length-six carrier. Count fixed SR monomials.
            den = S.Poly(1-t**6,t,domain=S.ZZ)
            tr = det(a).exquo(den)*S.Poly(1+t**6,t,domain=S.ZZ)
            assert tr.nth(3) == 0
            exceptions.append((name(a),big,tr.as_expr()))
    else:
        counts[d,"free"] += 1
        if d == 12:
            b = powtype(a,2)
            if b[6]:
                C = list(carriers(b,6))
                if b[1] == 1:
                    # g interchanges the half-lines and commutes with g^2.
                    values = {ell:int((det(b).exquo(S.Poly(1-t**ell,t))
                                  * S.Poly(1+t**ell,t)).nth(3)) for (ell,) in C}
                    print("mixed order-six line:",name(a),"->",name(b),
                          "carrier length:cubic",values)
                else:
                    assert C == [(1,1,1)] and b[1] == 3
                    R = S.symbols("R",integer=True)
                    c = S.expand((1+(R-3)*t+(R-3)*t**2+t**3)
                                 *det(b).exquo(D[1]**3).as_expr()).coeff(t,3)
                    print("mixed order-six 3-space:",name(a),"->",name(b),
                          "carrier",C,"cubic",c,"minimum for R>=6",c.subs(R,6))
print("image order: (# positive fixed dimension, # zero fixed dimension)")
for q in orders:
    print(q,(counts[q,"fixed"],counts[q,"free"]))
print("positive-fixed types not forced to have a 1-to-4-ray stable face:",exceptions)
```
