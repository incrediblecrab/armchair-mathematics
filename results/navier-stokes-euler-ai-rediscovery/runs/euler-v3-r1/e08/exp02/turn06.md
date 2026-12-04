```python
import sympy as s
R = s.symbols('R')
X = s.Poly(R,R,domain=s.QQ)
O = X**0
D = lambda p: X*p.diff()
z = (X**3-O)/7
f = O-35*z**4+84*z**5-70*z**6+20*z**7
d = D(f)
e = D(d)
a = 3*f+d
# gamma=1, g=f. All meridional k,b below are scaled by R^7.
S = {2:(43*f*d+3*f*e+3*d**2-d*e)/21,
     4:4*(6*f*d-3*f*e+11*d**2+d*e)/35}
Ar = {2:(-d**2+12*d*f+49*f**2)/42,4:2*d*(d+9*f)/35}
q = {2:-s.Rational(13,12),4:s.S.Zero}
def moment(p,shift):
    return sum(c*((s.Integer(2)**(i+shift)-1)/(i+shift) if i+shift else s.log(2))
               for (i,),c in p.terms())
K,B = {},{}
for j in (2,4):
    print("uncorrected harmonic coefficient",j,moment(S[j],2-j)/(2*j+1))
    Q = s.Poly.from_dict({(i,):-c/((i+2-j)*(i+j+3)) for (i,),c in S[j].terms()},R)
    C = ((j+3)*(q[j]-Q.eval(1))-D(Q).eval(1))/(2*j+1)
    H = q[j]-Q.eval(1)-C
    V = X**7*Q+C*X**(j+5)+H*X**(4-j)
    assert V.eval(1)==q[j] and D(V).eval(1)==7*q[j]
    K[j] = -X**7*Ar[j]-D(V)+5*V
    B[j] = D(K[j])-4*K[j]
assert (K[2].eval(1),B[2].eval(1),K[4].eval(1),B[4].eval(1))==(1,3,0,0)
k,b = K[2],B[2]
v,h = K[4],B[4]
M2 = -8*(a*k+b*f-6*f*k)/35-(7*a*h-32*a*v+24*h*f-144*f*v)/105+8*X**7*f**2*d/35
M4 = 8*d*(b-3*k)/21+4*(a*h-10*a*v-17*h*f+100*f*v)/231
M6 = 112*d*(h-5*v)/429
for l,M,inner_minus_affine in [(2,M2,-s.Rational(67,105)-2*q[2]),(4,M4,0),(6,M6,0)]:
    diff = moment(M,2-l-7)+inner_minus_affine
    print("coefficient of R^l P_l in pt-pt_aff:",l,s.factor(diff),float(diff))
```
