```python
import sympy as S
from itertools import combinations

# The scale-free family (1-x,1-x,1+x,1+x) includes all K_{s,s,t,t},
# x=(t-s)/(t+s). Its density is (3-x^2)/4.
x,b,a,z = S.symbols("x b a z", real=True)
w = [1-x,1-x,1+x,1+x]
n = sum(w)
A = S.ones(4)-S.eye(4)
U,V = S.zeros(4),S.zeros(4)
m = 0
for i,j in combinations(range(4),2):
    u = S.Matrix([int(k==i)-int(k==j) for k in range(4)])
    v = S.Matrix([1 if k in (i,j) else -1 for k in range(4)])
    m += w[i]*w[j]
    U += w[i]*w[j]*u*u.T
    V += w[i]*w[j]*v*v.T
m = S.factor(m)

def even_in_x(expr):
    p = S.Poly(S.expand(expr),x)
    assert all(k%2==0 for (k,),c in p.terms())
    return sum(c*z**(k//2) for (k,),c in p.terms())

def excess_numerator(K):
    M = (m*A+K).applyfunc(S.expand)
    return even_in_x(sum(w[i]*w[j]*M[i,j]**2 for i in range(4) for j in range(4))
                     - S.Rational(9,16)*n**2*m**2)

def quadratic_min(poly,var):
    c2,c1,c0 = S.Poly(poly,var).all_coeffs()
    return S.factor(-c1/(2*c2)), S.factor((4*c2*c0-c1*c1)/(4*c2)), S.factor(c2)

def roots_on_density_interval(expr):
    num,den = S.fraction(S.factor(expr))
    out=[]
    for p in (num,den):
        p=S.Poly(p,z)
        while p.degree()>0 and p.eval(0)==0:
            p=p.exquo(S.Poly(z,z))
        out.append(p.count_roots(0,S.Rational(3,4)))
    return out

m2=even_in_x(m**2)
cal=excess_numerator((S.Rational(3,2)-2*b)*U+b*V)
best,gap,lead=quadratic_min(cal,b)
gap=S.factor(gap/m2)
print("z=((t-s)/(s+t))^2; admissible 0<z<=3/4. n normalized to 4.")
print("Calibrated excess:",S.collect(S.factor(cal)/m2,b))
print("Unconstrained minimizer b(z):",best)
print("Minimum calibrated excess over ALL REAL b:",gap)
for label,expr in [("quadratic coefficient",lead),("b",best),
                   ("3/4-b",S.Rational(3,4)-best),("minimum",gap)]:
    print(label,"sign at 1/9",S.sign(expr.subs(z,S.Rational(1,9))),
          "numerator/denominator roots on interval after removing z-factors:",
          roots_on_density_interval(expr))
print("Leading calibrated excess at balance:",gap.as_leading_term(z))

# Do not conflate calibration failure with failure of every graph-specific
# kernel. Compute also the exact best graph-specific antisymmetric ray.
uncal=excess_numerator(a*U)
alpha,gap_u,lead_u=quadratic_min(uncal,a)
gap_u=S.factor(gap_u/m2)
print("Uncalibrated antisymmetric ray: optimal alpha",alpha,"excess",gap_u)
for label,expr in [("alpha",alpha),("ray excess",gap_u)]:
    print(label,"sign at 1/9",S.sign(expr.subs(z,S.Rational(1,9))),
          "roots on interval after removing z-factors:",roots_on_density_interval(expr))
print("At K_1,1,2,2: exact best pure-u alpha",alpha.subs(z,S.Rational(1,9)),
      "unscaled n=6 excess",S.factor(S.Rational(9,4)*gap_u.subs(z,S.Rational(1,9))))
print("At K_k,k,k+1,k+1 the squared norms scale by ((2k+1)/2)^2"
      " and z=1/(2k+1)^2.")
```
