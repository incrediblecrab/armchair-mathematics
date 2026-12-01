```python
from fractions import Fraction
from itertools import permutations
import sympy as sp

t = sp.symbols("t", nonnegative=True)
rows = {
    (0,0,0):(5639,168637,301212), (1,0,0):(4929,134634,228306),
    (1,1,0):(3705,94974,155340), (2,0,0):(1206,30993,50817),
    (1,1,1):(2199,54948,88677), (2,1,0):(756,18696,29964),
    (3,0,0):(66,1727,2882), (2,1,1):(327,8163,13167),
    (2,2,0):(117,2889,4617), (3,1,0):(33,837,1368),
    (2,2,1):(27,702,1161), (3,1,1):(9,234,387), (3,2,0):(3,78,129),
}
for label, (A,B,C) in (("a=b=c=2+t",(t,t,t)), ("a=b=2, c=2+t",(0,0,t))):
    p = [sp.Poly(sum(v[j]*sum(A**i*B**k*C**l for i,k,l in set(permutations(e)))
                     for e,v in rows.items()),t) for j in range(3)]
    d = [(C+1)**2*((6*C+15)*(A+B)+25*C+61),
         (A+B)*(126*C**3+666*C**2+1134*C+624)+523*C**3+2751*C**2+4665*C+2558,
         (A+B)*(171*C**3+1017*C**2+2007*C+1311)+711*C**3+4227*C**2+8337*C+5441]
    n = [u+sp.Poly(v,t) for u,v in zip(p,d)]
    trend = p[0]*p[2]*n[1]**2-n[0]*n[2]*p[1]**2
    print(label)
    print("Pappus minus non-Pappus collision ratio: numerator signs in ascending powers",
          [int(sp.sign(v)) for v in reversed(trend.all_coeffs())])
    print("exact number of positive sign-numerator roots",trend.count_roots(0,sp.oo))
    for name,g in (("Pappus",p),("non-Pappus",n)):
        assert g[0].degree()+g[2].degree()==2*g[1].degree()
        print(name,"limiting ratio",Fraction(int(4*g[0].LC()*g[2].LC()),int(g[1].LC()**2)))
    if trend.LC()<0:
        k=0
        while trend.eval(k)>=0:
            k+=1
        tail=sp.Poly(trend.as_expr().subs(t,t+k),t)
        print("first negative at t =",k,"all translated coefficients negative:",max(tail.all_coeffs())<0)
        for h in (k-1,k):
            print("t =",h,"ratios (Pappus, non-Pappus)",
                  [Fraction(int(4*g[0].eval(h)*g[2].eval(h)),int(g[1].eval(h)**2))
                   for g in (p,n)])
```
