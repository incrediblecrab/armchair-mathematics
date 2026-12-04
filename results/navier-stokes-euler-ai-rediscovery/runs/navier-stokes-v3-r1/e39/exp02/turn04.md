```python
import sympy as S

# Compute one further time derivative by spatial Taylor jets at (0,0).
x,y,z,U = S.symbols("x y z U", real=True)
X = (x,y,z)
K = S.QQ.poly_ring(U)
def pol(f):
    return S.Poly(f,*X,domain=K)
zero = pol(0)
def cut(p,n):
    return S.Poly.from_dict({m:c for m,c in p.terms() if sum(m)<=n},*X,domain=K)
def origin(p):
    return p.coeff_monomial((0,0,0))
def lap(p):
    return sum((p.diff(v).diff(v) for v in X),zero)
def curl(v):
    return [v[(i+2)%3].diff(X[(i+1)%3])-v[(i+1)%3].diff(X[(i+2)%3])
            for i in range(3)]
def adv(v,w,n):
    return [cut(sum((cut(v[j],n)*cut(p.diff(X[j]),n) for j in range(3)),zero),n)
            for p in w]

s = x*x+y*y+z*z
Bv = (-y,x-y,z)
Q = z*z-y*y
g = sum((-s)**k/S.factorial(k) for k in range(4))
u = [cut(pol(U*g*((1-2*s/3)*v+2*t*Q/3)),7) for t,v in zip(X,Bv)]
w = curl(u)
p4 = pol(U**2*(-26*x**4/63 + 4*x**3*y/21 - 2*x*x*y*y/3 - 4*x*x*z*z/21
              + 17*x*x/105 + 4*x*y**3/21 + 4*x*y*z*z/21 + 2*x*y/45
              - 2*y**4/63 - 10*y*y*z*z/21 + 2*y*y/105 + 4*z**4/9 - 19*z*z/105))
pt33 = 8*U**2+U**3*(S.Rational(986,8505)+6*S.sqrt(2)*S.atan(S.sqrt(2))/7)

u1 = [cut(lap(ui)-c-p4.diff(xi),3) for ui,c,xi in zip(u,adv(u,u,3),X)]
w1 = [cut(lap(wi)+a-b,4) for wi,a,b in zip(w,adv(w,u,4),adv(u,w,4))]
assert all(cut(a-b,2).is_zero for a,b in zip(curl(u1),w1))
w2 = [cut(lap(wi)+a+b-c-d,2) for wi,a,b,c,d in
      zip(w1,adv(w1,u,2),adv(w,u1,2),adv(u1,w,2),adv(u,w1,2))]
a = origin(u[2].diff(z))
a1 = origin(u1[2].diff(z))
La1 = origin(lap(u1[2].diff(z)))
a2 = La1-2*a*a1-pt33
W,W1,W2 = (origin(v[2]) for v in (w,w1,w2))
assert S.expand(W2-(a1*W+a*W1+origin(lap(w1[2]))))==0
Lw2 = origin(lap(w2[2]))
W3 = a2*W+2*a1*W1+a*W2+Lw2
R = S.factor(W1/W**2)
R1 = S.factor(W2/W**2-2*W1**2/W**3)
R2 = S.expand(W3/W**2-6*W1*W2/W**3+6*W1**3/W**4)
assert R.subs(U,100)==S.Rational(5,12) and R1.subs(U,100)==-S.Rational(52741,630)
print("Delta a_t:",La1)
print("Delta omega_{3,tt}:",Lw2)
print("R''(0) for amplitude U:",S.collect(R2,U))
print("R''(0) for U=100:",S.simplify(R2.subs(U,100)),R2.subs(U,100).evalf(15))
```
