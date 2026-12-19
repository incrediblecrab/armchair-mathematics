```python
import sympy as s
from fractions import Fraction as F

# Test all rational growing bases q>1 in the bipartite branch, without
# a valency cutoff. Rational q is not the same as rational beta.
q, z, h = s.symbols("q z h", positive=True)  # z=q**d
K = (z-1)/(q**2-1)
T = (z-q**2)/(q*(q**2-1))
k, th = h*K, h*T
beta = q+1/q
mu = s.factor(((beta+2)*k-(k*k+th*th-beta*k*th)) /
              ((beta+1)*th-k+beta+2))
N = q*(q+1)-(q-1)*h
err = s.factor(mu-N)
print("even d, k=h*[d/2]_(q^2): c2 =",mu)
print("c2 minus integer limiting value:",err)
print("denominator after clearing:",s.factor(h*(z-q**3)+q*(q-1)*(q+1)**2))

# When q=A/B is reduced, the denominator of beta is AB. Positive
# growth requires (AB)^L < q^L for odd d, or (AB)^L < q^L*(q+1)
# for even d, L=floor((d-1)/2). The odd case is impossible. In the
# even case B^(2L)<q+1. Failure required q<d-2, so B>=2 is impossible
# already for even d>=6. Thus q is an integer. In even diameter the
# primitive integral spectral scale then gives k=h*K for integer h:
# K=1+q^2+...+q^(d-2) is coprime to the central eigenvalue q^L.
# Positive growth and the symmetric bound give 1<h<q+1.
# Check the strict |err|<1 symbolically for z>=q^12, 2<=h<=q.
num, den = s.fraction(err)
if s.Poly(den,z).LC().could_extract_minus_sign():
    num, den = -num, -den
x,y,v = s.symbols("x y v",nonnegative=True)
def orthant(expr):
    expr = expr.subs(z,q**12+v).subs(q,h+x).subs(h,2+y)
    coeff = s.Poly(expr,x,y,v)
    return (min(coeff.coeffs()),coeff.coeff_monomial(1))
print("orthant checks for den, den+num, den-num:",
      [orthant(f) for f in (den,den+num,den-num)])
for f in (den,den+num,den-num):
    mn,constant = orthant(f)
    assert mn>0 and constant>0
print("possible zero-error factors:",s.factor(num))
for d,Q,H in [(14,2,2),(16,3,2),(24,5,5)]:
    sub={q:Q,z:Q**d,h:H}
    print("sample d,q,h",d,Q,H,"c2",mu.subs(sub),"nearest limit",N.subs(sub))

# Explore an all-diameter arithmetic obstruction also for irrational q
# with rational beta. Write a=w*z/(1-w) in (0,q]; e=1/z. Derive c_i
# from (7), keeping mu=c2 exact rather than rounding a.
a,e = s.symbols("a e",positive=True)
u1 = (1-e*q*q)/(q*(1-e))
w = a*e/(1+a*e)
def V(i):
    return 1-(1-u1)*((1-w)*q*(1-q**(-i))+w*(q**i-1))/(q-1)
def C(i):
    return s.factor((u1*V(i)-V(i+1))/(V(i-1)-V(i+1)))
KK = s.factor(1/C(1))
def ci(i):
    return s.factor(KK*C(i))
M, C3 = ci(2), ci(3)
P = s.factor((q*q+q+1)*(M-q))
err3 = s.factor(C3-P)
print("c2 limit",s.factor(M.subs(e,0)),"; c3 minus (q²+q+1)(c2-q):",err3)
assert s.factor(err3.subs(e,0))==0

# For q irrational, beta=p/r rational, integrality of mu and c3 gives
# a norm gap. A=(beta+1)*(1+q*(mu-beta)) equals P. Both r^3*A and
# r^3*conjugate(A) are algebraic integers (rq satisfies X²-pX+r²=0).
# In fact the exact norm polynomial only needs a denominator r^4.
b,m,c = s.symbols("b m c")
A = (b+1)*(1+q*(m-b))
Abar = (b+1)*(1+(b-q)*(m-b))
norm = s.factor(s.rem(s.expand((c-A)*(c-Abar)),q*q-b*q+1,q))
print("norm polynomial:",s.collect(s.expand(norm),c))
print("degree in beta:",s.degree(norm,b))
assert s.degree(norm,b)<=4
# A rational zero forces m=beta (then P=beta+1) if q is irrational.
# The resulting exact err3 and its sign will distinguish it from a hit.
print("factorization numerator err3:",s.factor(s.fraction(err3)[0]))
```
