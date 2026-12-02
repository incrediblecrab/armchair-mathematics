```python
import sympy as S
from math import factorial

h, n, s = S.symbols("h n s")
def ch(z, j):
    return S.prod(z-i for i in range(j))/S.Integer(factorial(j))

def K(z):
    return S.Matrix([ch(z-1,3), 4*ch(z,3)-2*z+3, ch(z,2)-1])

# A size-dependent separating line through the normalized contributions
# of the two extreme possible hyperplane sizes, 4 and n-1.
def D(z):
    return (K(z)-ch(z,4)*K(n)/ch(n,4)).applyfunc(S.factor)

P, Q = D(4), D(n-1)
det = S.factor(P[0]*Q[2]-Q[0]*P[2])
z = S.factor((P[1]*Q[2]-Q[1]*P[2])/det)
w = S.factor((P[0]*Q[1]-Q[0]*P[1])/det)
print("endpoint determinant:", det)
print("intercept z, slope w:", z, w)
V = D(h)
gap = S.factor(V[1]-z*V[0]-w*V[2])
print("exact chord gap B-zA-wC:", gap)
margin = S.factor(z*w-S.Rational(28,5))
print("product margin over 28/5:", margin)
print("limit n times margin:", S.limit(n*margin,n,S.oo))

# Express the sign of the interior gap on its entire domain h>=5,n>=h+2.
def shifted_sign(f, subs, vars):
    a,b = S.fraction(S.factor(f))
    out = []
    for g in (a,b):
        for v,val in subs:
            g = g.subs(v,val)
        coeff = S.Poly(g,*vars).coeffs()
        out.append((len(coeff),min(coeff),max(coeff)))
    return out

k = S.symbols("k")
print("numerator/denominator signs after shifting, as (count,min,max):")
for name,f in [("z",z),("w",w),("margin",margin)]:
    print(name,shifted_sign(f,[(n,6+s)],(s,)))
print("interior gap",shifted_sign(gap,[(n,h+2+k),(h,5+s)],(s,k)))
print("n=5 (Boolean) D4 and full triple:", list(P.subs(n,5)),list(5*P.subs(n,5)))
```
