```python
import sympy as s
m = s.symbols('m')
P = lambda n: s.legendre(n,m)
S = 1-m*m
f,a,k,b = s.symbols('f a k b')
B0,B2 = s.symbols('B0 B2')
def I(poly):
    return sum(2*c/(i+1) for (i,),c in s.Poly(poly,m).terms() if i%2 == 0)
for l in (2,4,6):
    L = P(l)
    rr,rt = (l+1)*(l+2)*L,(l+2)*L.diff(m)
    tt = S*L.diff(m,2)-m*L.diff(m)-(l+1)*L
    pp = -m*L.diff(m)-(l+1)*L
    for j in (2,4):
        U,T = f*P(2),-a*P(2).diff(m)/6
        W,V = k*P(j),-b*P(j).diff(m)/(j*(j+1))
        print(l,j,s.factor(I(rr*U*W+rt*S*(U*V+T*W)+tt*S*T*V)))
    print(l,"swirl",s.factor(I(pp*S*(B0+B2*m*m))))
gamma = s.symbols('gamma')
x = s.symbols('x:3')
rr = sum(t*t for t in x)
A = s.Matrix([[-s.Rational(1,2),-gamma,0],[gamma,-s.Rational(1,2),0],[0,0,1]])
# Interior ball: fourth-degree part of N*(y_i y_j 1_ball) is
# -|x|^2 x_i x_j / 14 + delta_ij |x|^4 / 140.
ball = s.expand(2*sum(A[i,k]*A[j,h]*s.diff(
    -rr*x[k]*x[h]/14 + (rr**2/140 if k==h else 0),x[i],x[j])
    for i in range(3) for j in range(3) for k in range(3) for h in range(3)))
cz,cr = ball.coeff(x[2],2),ball.coeff(x[0],2)
print("ball pt monopole, quadrupole:",s.factor((cz+2*cr)/3),s.factor(2*(cz-cr)/3))
# Convective radial coefficients needed to compute k_2 and k_4
d,g = s.symbols('d g')
U,T = f*P(2),-(3*f+d)*m/2
ar = U*(U+d*P(2))-S*(T*U.diff(m)+T*T+g*g)
print("A_2, A_4:",[s.factor((2*j+1)*I(ar*P(j))/2) for j in (2,4)])
```
