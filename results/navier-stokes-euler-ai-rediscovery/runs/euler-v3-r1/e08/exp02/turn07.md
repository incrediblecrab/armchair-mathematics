```python
import sympy as s
R = s.symbols('R')
X = s.Poly(R, R, domain=s.QQ)
O = X**0
D = lambda p: X*p.diff()
def scale(p, n, d):
    return p.mul_ground(s.Rational(n, d))
def moment(p, shift):
    ans = s.S.Zero
    for (i,), c in p.terms():
        n = i + shift
        ans += c*((s.Integer(2)**n-1)/n if n else s.log(2))
    return ans

z = scale(X**3-O, 1, 7)
f = O-35*z**4+84*z**5-70*z**6+20*z**7
d = D(f)
e = D(d)
a = 3*f+d
# gamma=1, g=f. Source S_j and convective radial acceleration Ar_j.
S = {2:scale(43*f*d+3*f*e+3*d**2-d*e,1,21),
     4:scale(6*f*d-3*f*e+11*d**2+d*e,4,35)}
Ar = {2:scale(-d**2+12*d*f+49*f**2,1,42),
      4:scale(d*(d+9*f),2,35)}
q = {2:-s.Rational(13,12), 4:s.S.Zero}
K,B = {},{}
for j in (2,4):
    unc = moment(S[j],2-j)/(2*j+1)
    weight = {2:s.Rational(12,7),4:s.Rational(30,11)}[j]
    print("j, uncorrected core coefficient, c_j times shell radial moment:",
          j, unc, (unc-q[j])/weight)
    # Q=p_j/R^2 on 1..2: particular solution plus both homogeneous powers.
    Q = s.Poly.from_dict({(i,):-c/((i+2-j)*(i+j+3))
                           for (i,),c in S[j].terms()},R,domain=s.QQ)
    assert D(D(Q))+5*D(Q)+(2-j)*(j+3)*Q == -S[j]
    C = ((j+3)*(q[j]-Q.eval(1))-D(Q).eval(1))/(2*j+1)
    H = q[j]-Q.eval(1)-C
    V = X**7*Q+X**(j+5)*C+X**(4-j)*H
    assert V.eval(1)==q[j] and D(V).eval(1)==7*q[j]
    # K=R^7 times the radial coefficient of u_t/R; B=R^7(D+3)(K/R^7).
    K[j] = -X**7*Ar[j]-D(V)+5*V
    B[j] = D(K[j])-4*K[j]
assert (K[2].eval(1),B[2].eval(1),K[4].eval(1),B[4].eval(1))==(1,3,0,0)

k,b = K[2],B[2]
v,h = K[4],B[4]
M2 = (scale(a*k+b*f-6*f*k,-8,35)
      -scale(7*a*h-32*a*v+24*h*f-144*f*v,1,105)
      +scale(X**7*f**2*d,8,35))
M4 = scale(d*(b-3*k),8,21)+scale(a*h-10*a*v-17*h*f+100*f*v,4,231)
M6 = scale(d*(h-5*v),112,429)
diff = {}
for l,M,inner_minus_affine in [(2,M2,-s.Rational(67,105)-2*q[2]),
                               (4,M4,0),(6,M6,0)]:
    diff[l] = s.expand(moment(M,2-l-7)+inner_minus_affine)
    print("coefficient of R^l P_l in pt-pt_aff:", l, diff[l], float(diff[l]))
assert diff[6] == -s.Rational(240907317398395571672925387840614275776,
                                1112861067332468302907691348027728931515)
```
