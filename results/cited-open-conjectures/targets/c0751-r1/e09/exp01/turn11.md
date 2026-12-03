```python
from sympy import symbols, Poly, cancel, fraction, Matrix
from itertools import product

# Coefficient extraction with arbitrary Laurent polynomials in Z as entries.
for r in (0,1):
    degT = 3-2*r
    lo, hi = -1, 10-3*degT
    for s in (-6,5,-3,2,0):
        terms = [(i,s+5-3*i) for i in range(degT+1)
                 if lo <= s+5-3*i <= hi and (s+5-3*i)%2]
        print("deg_Y U",r,"s",s,"H_s=sum t_i K_j:",terms)

Z,g,p,ps,a,c,t,v = symbols("Z g p ps a c t v",nonzero=True)
def zero2(expr):
    num,den = fraction(cancel(expr))
    assert not Poly(den,Z,g,p,ps,a,c,t,v,modulus=2).is_zero
    return Poly(num,Z,g,p,ps,a,c,t,v,modulus=2).is_zero

# t=t0, v=t1*. K[-1]=p, K[7]=g^2 p*. No uniform enumeration bound.
m = {-11:(v*p/g**2)**2/Z, 5:(v*ps)**2/Z}
ms = {11:Z*(t*p)**2, -5:Z*(t*g**2*ps)**2}
edge = a**2*m[-11]+c**2*ms[11]
unwanted = a**2*m[5]+c**2*ms[-5]
print("four-apex determinant zero:",zero2(m[-11]*ms[-5]+m[5]*ms[11]))
print("s=0 cancellation syzygy:",zero2(m[-11]*unwanted+m[5]*edge))
print("first edge factored:",
      zero2(Z*g**4*edge-p**2*(a*v+Z*g**2*c*t)**2))

# No second outer edge equation is needed: w(c)=w(b) by reciprocity.
# Width equations for variables w(L),w(C),w(t0),w(b),w(a),w(t1).
# Equal ranges of LM and MT; L=t0*b^2; a*t1*=Z*g^2*c*t0.
E = Matrix([[2,1,0,0,0,0],[1,0,-1,-2,0,0],[0,0,-1,-1,1,1]])
print("strictly positive combination from these three equalities:",
      tuple(Matrix([[2,-2,1]])*E))

# Once a,b are monomials, c=g*b*, e=g*a* give ae=bc
# for ANY exponent values, not just within a tested k.
i,j,h = symbols("i j h",integer=True)
print("exponent of ae minus exponent of bc:",(i+(h-i)-j-(h-j)).expand())

# Directly check which nontrivial degree-one k=1 forms actually pass
# all four x-boundary tests in the given 46-point control, and extract
# the single extremal collision as an ordinary pair of integer points.
A,B = (1,3,5,15),(5,15,4,12)
bits = int("100041000a1aa47251308009240050",16)
mids = [(x,z) for x in range(-11,12,2) if x!=1
              for z in range(-11,12,2) if z!=1]
S = sorted({(y*(-5+3*i),y,y*(-5+3*j)) for y,cols in ((-1,A),(1,B))
            for i,h in enumerate(cols) for j in range(4) if h>>j&1}
           | {(-1,2,-1)} | {(x,0,z) for t,(x,z) in enumerate(mids) if bits>>t&1})
from collections import defaultdict
levels = defaultdict(list)
for x,y,z in S:
    levels[257*x+12*y+z].append((x,y,z))
print("46-point control: repeated levels and exact multiplicities",
      {v:pts for v,pts in levels.items() if len(pts)>1},"m =",len(levels))
```
