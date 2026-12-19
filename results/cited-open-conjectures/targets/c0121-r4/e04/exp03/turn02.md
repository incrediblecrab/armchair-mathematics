```python
import sympy as s
from math import comb

U,V = s.symbols("U V")
rows = [
    [[8],[8]],
    [[216,384,296,84],[306,310,144,24],[132,76,16]],
    [[36,324,1116,1944,1836,900,180],[108,432,828,837,432,90],
     [108,252,288,162,36],[36,54,36,9]],
]
def newton(x,k):
    return s.prod(x-j for j in range(k))/s.factorial(k)

A,B,C = [s.factor(sum(t*newton(U,k)*newton(V,l)
                      for k,row in enumerate(table) for l,t in enumerate(row)))
         for table in rows]
for name,p in zip("ABC",(A,B,C)):
    print(name,"=",p)
R = s.factor(B**2/(A*C))
RV = s.factor(s.limit(R,V,s.oo))
RU = s.factor(s.limit(R,U,s.oo))
print("V->infinity at fixed U:",RV,"; U->infinity at fixed V:",RU)
print("fixed-U integer minimum candidate:", RV.subs(U,2),
      "forward difference:",s.factor(RV.subs(U,U+1)-RV))

# Try a sharp all-integer bound, splitting the U-axis at the candidate.
bound = RV.subs(U,2)
P = s.Poly(s.expand(bound.q*B**2-bound.p*A*C),U,V)
def diffs(xs):
    while xs:
        yield xs[0]
        xs = [b-a for a,b in zip(xs,xs[1:])]
def certificate(p):
    p = s.Poly(p,U,V)
    K,L = p.degree(U),p.degree(V)
    f = s.lambdify((U,V),p.as_expr(),modules="sympy")
    rows = [list(diffs([p.eval({U:k,V:l}) for l in range(L+1)]))
            for k in range(K+1)]
    N = {(k,l):z for l in range(L+1)
         for k,z in enumerate(diffs([r[l] for r in rows])) if z}
    return len(N),min(N.values()),N.get((0,0),0),[(ij,z) for ij,z in N.items() if z<0][:8]
for label,p in [("U=0",P.as_expr().subs(U,0)),("U=1",P.as_expr().subs(U,1)),
                ("U=2+t",P.as_expr().subs(U,U+2))]:
    print("sharp bound",label,"(nonzeros,min,constant,first negative):",certificate(p))
print("B-A ordinary coefficients minimum:",min(s.Poly(B-A,U,V).coeffs()))
```
