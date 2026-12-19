```python
from fractions import Fraction
from math import comb, factorial
import sympy as s

a,w = s.symbols("a w")
u,b,d = a+1,w+1,a+w+2

def C(x,k):
    return s.prod(x-i for i in range(k))/s.factorial(k) if k>=0 else s.S.Zero

# All symbolic terms below are normalized by 4*b!*u!/d!.
G = (u+1)*(u+2)*(u+3)*(u+3*b+7)/s.prod(d+j for j in range(1,6))
D = s.prod(d+j for j in range(1,8))
Knum = s.factor(sum((-1)**h*(2*C(u+4,6-h)+C(u+4,5-h))*C(u+h,h)
                    *s.prod(d+j for j in range(1,8) if j!=h+1) for h in range(7)))
K = Knum/D

# Upper bound for the subtractive cofactors:
# (a-1)/(a+2w+7) * integral x^(a+3)(1-x)^(w+3)(3-x) dx
U = ((a-1)*(a+2)*(a+3)*(w+2)*(w+3)*(2*a+3*w+20)
     /((a+2*w+7)*(a+w+8)*s.prod(d+j for j in range(1,6))))
lower = s.factor(G+K-U)
num,den = s.fraction(lower)
print("K numerator factored:",Knum)
print("lower bound denominator:",den)
shift = s.Poly(num.subs({a:a+1,w:w+3},simultaneous=True),a,w)
print("lower numerator at a=A+1,w=W+3: degree, terms, min coefficient, constant:",
      shift.total_degree(),len(shift.terms()),min(shift.coeffs()),shift.TC())
print("negative numerator monomials:",[(p,c) for p,c in shift.terms() if c<0])
print("lower bound over G at (a,w)=(1,3),(3,3),(30,10),(10,100):",
      [s.cancel((lower/G).subs({a:i,w:j})) for i,j in [(1,3),(3,3),(30,10),(10,100)]])

def formula(A,W):
    par = {a:A,w:W}
    d0 = A+W+2
    norm = Fraction(4*factorial(W+1)*factorial(A+1),factorial(d0))
    val = norm*Fraction((G+K).subs(par))
    for h in range(1,A):
        e = W+2+h
        weight = 2*comb(W+h-3,h-1) - (comb(W+h-4,h-2) if h>=2 else 0)
        val -= Fraction(4*weight*factorial(d0)*factorial(e)*(d0-e),factorial(d0+e+2))
    bound = norm*Fraction(lower.subs(par))
    assert val >= bound, (A,W,val,bound)
    return val

known = {(2,5):Fraction(9676,14549535),(3,3):Fraction(5249,3063060),
         (4,3):Fraction(8363,8314020),(1,3):Fraction(541,90090)}
for p,x in known.items():
    y = formula(*p)
    print("exceptional exact sum",p,y,"matches independent count:",y==x)
    assert y==x
```
