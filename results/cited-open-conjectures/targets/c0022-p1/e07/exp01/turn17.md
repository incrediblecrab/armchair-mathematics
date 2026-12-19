```python
from fractions import Fraction as F
from math import gcd
import sympy as s

# Test why all 1,424 lattices in turn 16 failed already at c_d.
# Work in Z[1/r] with beta=p/r reduced, t=a/b reduced, and put
# G_i=b*g_i, H=G_d, Y=sum(G_i), Z=a*(k-theta1)-b*(theta1-theta2).
# The two terminal cosine equations from turn 16, WITHOUT division, read
# c_d*H*(b^2+b*H-(b-a)*Y) = Y*(b*(a+b)+(Y-b)*Z).
#
# Reflect the substring G_2,...,G_d. Modulo its middle term (even d)
# or middle pair sum (odd d), it is antisymmetric by the recurrence.
# Hence Y=b and H=-a modulo this central divisor. The entire left
# side vanishes and the right side is b^2*(a+b), INDEPENDENT of Z.
x,a,b=s.symbols("x a b")  # x=beta
def central(d,G):
    m=d//2
    return G[m] if d%2==0 else G[m]+G[m+1]  # G[0] is G_1
for d in range(5,25):
    G=[b,a]
    for _ in range(2,d):
        G.append(s.expand(x*G[-1]-G[-2]))
    C=central(d,G)
    # Verify divisibility over Z, not merely in its fraction field.
    for expr in (sum(G)-b,G[-1]+a):
        quo,rem=s.div(expr,C,a)
        assert s.expand(rem)==0 and s.Poly(quo,x,a,b).domain==s.ZZ
    if d in (11,12):
        print("d",d,"central divisor =",s.collect(C,(a,b)))

def gcd_certificate(d,p,r,a,b):
    G=[F(b),F(a)]
    for _ in range(2,d):
        G.append(F(p,r)*G[-1]-G[-2])
    C=central(d,G)
    # Remove precisely the primes inverted in Z[1/r].
    v=abs(C.numerator)
    while v>1 and gcd(v,r)>1:
        v//=gcd(v,r)
    return C,v,b*b*(a+b)

for name,d,p,r,a0,b0 in [
    ("Higman-Sims double",5,3,1,3,7),
    ("bilinear forms 6x7 over F2",6,5,2,1,2),
    ("first d=11 formal survivor of terminal chord",11,481,192,1,2),
    ("first d=12 formal survivor of terminal chord",12,473,189,1,2)]:
    C,v,N=gcd_certificate(d,p,r,a0,b0)
    print(name,"central element",C,"required divisor",v,"of",N,
          "remainder",N%v)

# Specialize to a=1, b=eta. For i>=2 the integer
# r^(i-2)*G_i is p^(i-2) modulo every prime dividing r.
# The same coprimality holds for the middle pair sum after scaling
# by its largest denominator. Hence the FULL scaled central term
# must divide eta^2*(eta+1), even at unrestricted denominator r.
for d in range(5,23):
    m=d//2
    power=m if d%2 else m-1
    for p,r in [(3,1),(5,2),(473,189),(481,192),(938,375)]:
        for eta in (2,3,7):
            C,v,N=gcd_certificate(d,p,r,1,eta)
            if C:
                assert (C*r**power).denominator==1
                assert gcd(int(C*r**power),r)==1
                assert abs(C*r**power)==v

# At any strict hit q>eta, where beta=q+1/q; otherwise the margin
# is no larger than for pure decay. Thus beta>eta+1/eta and ratios
# G_(i+1)/G_i >= 1/eta by induction (start at equality).
# In particular the scaled central divisor is >= (r/eta)^(m-1)
# in even diameter, and >= eta*(r/eta)^m in odd diameter.
#
# The terminal chord bound ALSO supplies a lower bound on r.
# Write E=eta*p-r*(eta^2+1)>=1. The growing coefficient is
# w=(q-eta)/(eta*(q^2-1)), and q-eta=E*q/(r*(q*eta-1)).
q,e=s.symbols("q e",positive=True)
assert s.factor((q+1/q-e-1/e)-(q-e)*(q*e-1)/(q*e))==0
assert s.factor(q*(q*q-1)-e*(q*e-1)-(q-e)*(q*q+q*e-1))==0
# sqrt(1+1/eta) >= g_d > w*q^(d-1) > q^(d-5)/r.
# For eta>=2 and d>=11 this gives r/eta > (4/5)*eta^5 > eta^4.
assert F(3,2)<F(5,4)**2
assert F(4,5)*2>1
# Already m>=5, so either central divisor exceeds eta^2*(eta+1).
# Check the final uniform lower bound by a positive-coefficient shift.
h=s.symbols("h",nonnegative=True)
P=s.Poly((e**16-e**2*(e+1)).subs(e,h+2),h)
assert min(P.all_coeffs())>0
print("unbounded exclusion: d>=11, integer eta>=2, rational beta>2; no strict hit")

# eta=1: all g_i>=1 and nondecreasing, yet g_d<=sqrt(2)<2.
# Consequently n^2*g_(n+1)<2*n^2<(2*n+1)*S_n. For d<=10 the
# terminal chord polynomial already excludes hits for every real beta.
# Thus the rational-beta branch with m1<k (indeed, with local root
# -1-1/t attained) is excluded at EVERY diameter AND valency.
```
