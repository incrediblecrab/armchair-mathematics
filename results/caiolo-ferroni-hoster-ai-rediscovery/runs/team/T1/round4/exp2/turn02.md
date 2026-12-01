```python
from itertools import permutations
from fractions import Fraction
import sympy as s

A,B,C = X = s.symbols("A B C")
a,b,c = s.symbols("a b c")
rows = [
    ((0,0,0),(5639,168637,301212)), ((1,0,0),(4929,134634,228306)),
    ((1,1,0),(3705,94974,155340)), ((2,0,0),(1206,30993,50817)),
    ((1,1,1),(2199,54948,88677)), ((2,1,0),(756,18696,29964)),
    ((3,0,0),(66,1727,2882)), ((2,1,1),(327,8163,13167)),
    ((2,2,0),(117,2889,4617)), ((3,1,0),(33,837,1368)),
    ((2,2,1),(27,702,1161)), ((3,1,1),(9,234,387)),
    ((3,2,0),(3,78,129))]
def poly(e):
    return s.Poly(e,*X,domain=s.ZZ)

p = [s.Poly.from_dict({t:v[j] for e,v in rows for t in set(permutations(e))},
                      X,domain=s.ZZ) for j in range(3)]
d = list(map(poly, [
    (C+1)**2*((6*C+15)*(A+B)+25*C+61),
    (A+B)*(126*C**3+666*C**2+1134*C+624)+523*C**3+2751*C**2+4665*C+2558,
    (A+B)*(171*C**3+1017*C**2+2007*C+1311)+711*C**3+4227*C**2+8337*C+5441]))
n = [u+v for u,v in zip(p,d)]
for label,g in (("Pappus",p),("non-Pappus",n)):
    num, den = 4*g[0]*g[2], g[1]**2
    assert num.monoms() == den.monoms() and min(den.coeffs()) > 0
    bounds = [Fraction(int(u),int(v)) for u,v in zip(num.coeffs(),den.coeffs())]
    print(label, "all-size collision ratio bounded by", min(bounds), max(bounds))
    gap = 4*den - 15*num
    print("4g1^2-60g0g2: support, min nonzero, constant",
          len(gap.terms()),min(gap.coeffs()),gap.TC())

trend = p[0]*p[2]*n[1]**2 - n[0]*n[2]*p[1]**2
print("signed collision-ratio change numerator (omitting factor 4):",
      "terms",len(trend.terms()), "negative",sum(v<0 for v in map(int,trend.coeffs())),
      "min nonzero",min(trend.coeffs()),"constant",trend.TC())
subs = dict(zip(X,(a-2,b-2,c-2)))
es = (a+b+c,a*b+a*c+b*c,a*b*c)
maps = []
for j in range(3):
    expr = s.Poly(p[j].as_expr().subs(subs),a,b,c).as_expr()
    q, remainder, mapping = s.symmetrize(expr,(a,b,c),formal=True)
    assert remainder == 0 and s.expand(q.subs(mapping,simultaneous=True)-expr) == 0
    maps.append(s.Poly(q,*(t for t,_ in mapping)))
print("Pappus compact formula: powers of elementary symmetric e1,e2,e3 in a,b,c; gamma coefficient triple")
for e in sorted(set().union(*(q.monoms() for q in maps)),key=lambda t:(sum((j+1)*v for j,v in enumerate(t)),t)):
    print(e,tuple(q.coeff_monomial(e) for q in maps))
print("non-Pappus minus Pappus in original variables, as (a+b)*L(c)+K(c):")
for q in d:
    expr = s.expand(q.as_expr().subs(subs))
    L,K = expr.coeff(a),expr.subs({a:0,b:0})
    assert s.expand(expr-(a+b)*L-K)==0
    print(s.factor(L), ";", s.factor(K))
```
