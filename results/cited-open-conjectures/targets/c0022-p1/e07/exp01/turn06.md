```python
import sympy as s
from fractions import Fraction as F

# Test the remaining unbounded-diameter rational-beta bipartite branch
# using an integer norm constructed from c2 and c3. q itself need not
# be rational. A strict hit has 0<a<=q by the local PSD test in turn 2.
q,z,a = s.symbols("q z a",positive=True)
u = (z-q*q)/(q*(z-1))
def V(i):
    return 1-(1-u)*(z*q*(1-q**(-i))+a*(q**i-1))/((z+a)*(q-1))
def C(i):
    return s.factor((u*V(i)-V(i+1))/(V(i-1)-V(i+1)))
M = s.factor(C(2)/C(1))
c3 = s.factor(C(3)/C(1))
bb = q+1/q
A = (bb+1)*(1+q*(M-bb))
Ab = (bb+1)*(1+(M-bb)/q)
err=s.factor(c3-A)
print("c2-(q+1):",s.factor(M-q-1))
print("limiting c2 minus actual:",s.factor((q+1)*(a*q+1)/(a+1)-M))
print("c3 - A:",err)

# Exact positivity certificates on q>=2, 0<a<=q, z>=q^12.
# The substitution covers a<q. Verify the endpoint a=q separately.
x,y,j=s.symbols("x y j",nonnegative=True)
def positive(f,endpoint):
    N,D=s.fraction(s.factor(f))
    out=[]
    for p in (N,D):
        p=p.subs(z,q**12+j).subs(a, q if endpoint else q*y/(1+y))
        p=s.Poly(s.cancel(p.subs(q,2+x)).as_numer_denom()[0],x,y,j)
        coeff=p.coeffs()
        assert all(t>0 for t in coeff) or all(t<0 for t in coeff)
        assert any(ex[0]==0 and ex[2]==0 for ex,_ in p.terms())
        out.append(s.sign(coeff[0]))
    assert out[0]*out[1]==1
for f in (M-q-1, q*q+1-M, -err):
    for endpoint in (False,True):
        positive(f,endpoint)
print("certified q+1 < c2 < q^2+1 and c3<A on entire orthant")

# Clean uniform error bound. In turn 5's err3 formula the negative
# bracket has absolute value < a*(q²+q+1)+1 <= (15/8)*q³.
# The other growing factors have bounds q², q², 3q/2, 7q²/4;
# a/(a+1)<1 and the other denominator factors are >=1.
K=F(3,2)*F(7,4)*F(15,8)
assert K<5
# A-Ab=(beta+1)(q-1/q)(c2-beta) lies between 1 and (35/16)*q^4.
# Lower bound: beta+1>=7/2, q-1/q>=3/2, c2-beta>1-1/q>=1/2.
assert F(7,2)*F(3,2)*F(1,2)>1
print("bounds: 0 < A-c3 <",K,"* q^(10-d); 1 < A-Abar < (35/16)*q^4")

# Clear denominators of the *norm* only, not those of A and Abar.
b,m,c=s.symbols("b m c")
P=s.factor(s.rem(s.expand(
    (c-(b+1)*(1+q*(m-b)))*(c-(b+1)*(1+(b-q)*(m-b)))),
    q*q-b*q+1,q))
assert s.Poly(P,b,m,c).domain==s.ZZ and s.degree(P,b)==3
assert s.factor(P.subs({b:bb,m:M,c:c3}) - (c3-A)*(c3-Ab))==0
print("exact norm polynomial in beta:",s.Poly(P,b).all_coeffs())

# Why q>=2: for d>=13, L=floor((d-1)/2)>=6, and the denominator r
# of beta=p/r satisfies r<q*(q+1)^(1/L) (both parities, turn 3).
# If q<2 then r<2*3^(1/6)<3, so beta>=5/2, a contradiction.
assert 2**6*3<3**6
# In a failure q<d-2, so q+1<2^L and r<2q. For d>=25 this gives
# 0 < -r^3*P < 8*(35/16)*5*q^(17-d) <= (175/2)/256 <1.
# Nonzeroness follows from c3<A and c3>Abar, since A-c3<1.
const=8*F(35,16)*5
assert const*F(2)**(17-25)<1 and 5*F(2)**(10-25)<1
print("for every d>=25: negative integer norm has absolute value <",
      const*F(2)**(17-25))
print("With turns 1-3: no rational-beta bipartite strict hit at any diameter.")
```
