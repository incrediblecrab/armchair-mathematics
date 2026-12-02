```python
from collections import Counter, defaultdict
from math import gcd
import sympy as s

X, Z = s.symbols("X Z")
pending = [(3,6),(5,10),(7,14),(8,12),(9,18),(11,22),(13,26),
           (15,30),(16,20),(16,24),(20,24),(21,42),(28,36)]

def numerator(A, B, r):
    terms = defaultdict(int)
    for (i,), ci in A.terms():
        for (j,), cj in B.terms():
            terms[((1+r)*i+j, 6*i)] += ci*cj
            terms[(i+(1+r)*j, 6*j)] += ci*cj
    return s.Poly.from_dict(dict(terms), (X,Z), domain=s.ZZ)

proved = Counter()
unresolved = []
for a,b in pending:
    A, B = [s.Poly(s.cyclotomic_poly(n,X), X) for n in (a,b)]
    d = A.degree()
    assert B.degree() == d
    assert [r for r in range(6) if gcd((1+r)**2,6)==1] == [0,4]
    F, G = numerator(A,B,0), numerator(A,B,4)

    # Reciprocity gives G=(X^5 Z^6)^d F(X,1/(XZ)). This substitution
    # is a Laurent-ring involution, so it preserves irreducible factors
    # and multiplicities up to monomials. Neither F nor G has a monomial divisor.
    transformed = {(5*d+i-j, 6*d-j): c for (i,j),c in F.terms()}
    assert s.Poly.from_dict(transformed,(X,Z),domain=s.ZZ) == G
    assert F.eval(X,0).as_expr() == G.eval(X,0).as_expr() == 2

    # Full X-degree at Z=k preserves every factor's X-degree. A factor
    # of X-degree zero would divide F(0,Z)=2 and hence be a rational unit.
    possible = set(range(1,d+1))
    records = []
    for k in (2,3,5,7,11):
        f = F.eval(Z,k)
        assert f.degree() == F.degree(X) == 2*d
        unit, factors = f.factor_list()
        assert unit*s.prod(g**e for g,e in factors) == f
        degrees = [g.degree() for g,e in factors for _ in range(e)]
        sums = {0}
        for j in degrees:
            sums |= {i+j for i in sums}
        records.append((k,degrees))
        possible &= sums
        if not possible:
            break

    content = int(F.content())
    print((a,b), "content",content,"(Z, exact Q-factor degrees)",records,
          "possible smaller generic degrees",sorted(possible),flush=True)
    if possible:
        unresolved.append((a,b))
    else:
        proved[content] += 2

print("Additional classes certified as a scalar times one irreducible:",dict(proved))
print("Combined with turn 1:",dict(Counter({1:494})+proved))
print("Pairs needing a direct bivariate split test:",unresolved)
```
