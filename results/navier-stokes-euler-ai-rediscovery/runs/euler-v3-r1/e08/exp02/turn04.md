```python
import sympy as s
R, z = s.symbols('R z')
# f=1 on R<=1, this polynomial on [1,2], and 0 on R>=2.
# The splice is C^3: enough for G and for approximation in C^3 by smooth cutoffs.
q = (R**3-1)/7
f = s.Poly((1-35*z**4+84*z**5-70*z**6+20*z**7).subs(z,q),R)
D = lambda p: s.Poly(R,R)*p.diff()
d, e, j = D(f), D(D(f)), D(D(D(f)))
G35 = 300*f*d - 90*f*e - 30*f*j + 50*d*d + 10*d*e
# Particular solution (D+7)Z=35G; 35Y=Z(R)-Z(1)/R^7 on [1,2].
Z = s.Poly.from_dict({(k,):a/(k+7) for (k,),a in G35.terms()},R)
assert D(Z)+7*Z == G35
def moment(p, shift):
    # integral from 1 to 2 of R^shift p(R) dR/R
    assert all(k+shift != 0 for (k,),a in p.terms())
    return sum(a*(s.Integer(2)**(k+shift)-1)/(k+shift) for (k,),a in p.terms())
I = (moment(d*Z,-4)-Z.eval(1)*moment(d,-11))/35
C6 = s.Rational(112,429)*I
print("splice jets:",[(v.eval(1),v.eval(2)) for v in [f,d,e,j]])
print("degree-six coefficient of p_t:",C6)
print("certified bounds 1/100 < -C6 < 100:", s.Rational(1,100)<-C6<100)
print("numeric for orientation:",float(C6))
```
