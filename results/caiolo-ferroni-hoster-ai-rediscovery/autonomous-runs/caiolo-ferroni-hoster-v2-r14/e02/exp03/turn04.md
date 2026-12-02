```python
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp

# Use the leading terms of the individual flag sums from turn 3.
# Multiply in the binomial basis BEFORE taking the large-q limit.
# Positivity of all 25 discriminant coefficients would exclude even
# sequences m(q), n(q) that do not follow polynomial scales.
p, t = sp.symbols("p t")
terms = [
    [(10,p), (9,1+2*p), (8,1)],
    [(9,p), (9,3*p), (8,1+p)],
    [(7,p), (7,7*p), (7,2*p)],
    [(4,p), (4,11*p), (4,5*p)],
    [(0,1), (0,11), (0,5)],
]

def overlap(i,k,I):
    # Ordered pair of sets of sizes i,k whose union is a fixed I-set.
    return comb(I,i)*comb(i,i+k-I) if max(i,k) <= I <= i+k else 0

def leading_product(I,J,x,y):
    degree = -1
    lead = 0
    for i,j,k,l in product(range(3), repeat=4):
        w = overlap(i,k,I)*overlap(j,l,J)
        if not w:
            continue
        a,b = terms[i+j][x], terms[k+l][y]
        d = a[0]+b[0]
        if d > degree:
            degree,lead = d,0
        if d == degree:
            lead += w*a[1]*b[1]
    return degree,sp.expand(lead)

def positive_on_unit_interval(f):
    # p=t/(1+t) covers (0,1); check p=1 separately.
    d = sp.degree(f,p)
    poly = sp.Poly(sp.cancel((1+t)**d*f.subs(p,t/(1+t))),t)
    return all(c >= 0 for c in poly.all_coeffs()) and f.subs(p,1)>0

ratio = []
for I in range(5):
    for J in range(I,5):
        e,b = leading_product(I,J,1,1)
        f,ac = leading_product(I,J,0,2)
        d = max(e,f)
        delta = sp.expand((b if e==d else 0)-4*(ac if f==d else 0))
        ok = delta != 0 and positive_on_unit_interval(delta)
        print((I,J), "degree",d,"leading D:",sp.factor(delta),
              "positive for all 0<p<=1:",ok)
        if e==f:
            v = sp.cancel((b/(4*ac)).subs(p,sp.Rational(1,2)))
        else:
            v = sp.oo if e>f else 0
        ratio.append((v,I,J))
print("half-density: smallest leading B^2/(4AC) coefficient ratios:",
      sorted(ratio)[:8])
```

