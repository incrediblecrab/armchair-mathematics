```python
import sympy as S
n = S.symbols('n', positive=True)
w, p = 1/n, n
T = 1/(p+S.Rational(1,2))
# Breakpoints of the ACTUAL positive saving for the boundary-tracking pair
# from turn 1. k is the clipped width of the common x interval; the
# ordinate below is k - (M - |V1 union V2|), not just k.
l = -(1+w/2+T)/(p+w+S.Rational(3,2))
a = -(1-w/2)*T
b = -w/(2*p+2*w-1)
r = w/(2*p+2*w+3)
ts = [l,-T,a,b,0,r]
ys = [0,w*(S.Rational(1,2)-T),w*(1+a),w*(1+b),w/2,0]
D = S.factor(sum((v-u)*(y+z)/2 for u,v,y,z in zip(ts,ts[1:],ys,ys[1:])))
print("D(n) =",D)
print("exact at n=4,128:",D.subs(n,4),D.subs(n,128))
print("breakpoint spacings:",[S.factor(v-u) for u,v in zip(ts,ts[1:])])
# Lower-bound BOTH prices together using the larger speed. Certify the
# resulting squared deficit by coefficients after shifting n >= 4.
Clo2 = w**2*(1+T)**2/((p+w)**2+S.Rational(3,4))
num,den = S.fraction(S.factor(Clo2-D**2))
def positive_shift(poly):
    P = S.Poly(poly.subs(n,n+4),n)
    return (P.degree(), min(P.all_coeffs()),all(c>0 for c in P.all_coeffs()))
print("certificate (degree, min coeff, positive) for numerator and denominator:",
      positive_shift(num),positive_shift(den))
# Leading exact cooperation deficit against the full sum, including
# the first two corrections in the near-parallel high-speed regime.
z=S.symbols('z',positive=True)
def expansion(expr,order):
    return S.series(expr,z,0,order).removeO().expand()
dz=S.factor(D.subs(n,1/z))
cz=z*z*(1+2*z/(2+z))/2*(1/S.sqrt(1+3*z*z/4)+
                             1/S.sqrt((1+z*z)**2+3*z*z/4))
print("D/C =",expansion(expansion(dz/z**2,4)/expansion(cz/z**2,4),4),"+ O(z^4), z=1/n")
```
