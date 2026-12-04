```python
import sympy as S
from collections import defaultdict
from functools import lru_cache

x,y,z,q,h = S.symbols("x y z q h", real=True)
X = (x,y,z)
V = S.Matrix(X)
B = S.Matrix([[0,-1,0],[1,-1,0],[0,0,1]])
s = V.dot(V)
P = (1-2*s/3)*B*V + S.Rational(2,3)*V*V.dot(B*V)
def D(p,j,b):
    return S.expand(S.diff(p,X[j])-2*b*X[j]*p)
def J(v,b):
    return S.Matrix(3,3,lambda i,j:D(v[i],j,b))
def lap(p,b):
    return S.expand(sum(D(D(p,j,b),j,b) for j in range(3)))
M = J(P,1)
G = S.Poly((M*M).trace(),*X,domain=S.QQ)
d = P.applyfunc(lambda p:lap(p,1))
adv = (M*P).applyfunc(S.expand)
gens = (*X,q)
def poly(p):
    return S.Poly(p,*gens,domain=S.QQ)
@lru_cache(None)
def avg(m):
    if any(k%2 for k in m): return S.S.Zero
    return S.prod(S.factorial2(k-1) for k in m)/S.factorial2(sum(m)+1)
def T33(p,b):
    # Hessian of (-Delta)^(-1) at zero for exp(-b*s)*p.
    coeff=defaultdict(int)
    for (i,j,k,l),c in p.terms():
        n=i+j+k
        if n==0:
            coeff[0,l] -= c/3
        elif n%2==0:
            w=3*avg((i,j,k+2))-avg((i,j,k))
            coeff[n//2,l] += c*w*S.factorial(n//2-1)/2
    return S.factor(sum(c*q**l/b**k for (k,l),c in coeff.items() if c))
A2 = T33(poly(2*(M*J(d,1)).trace()),S.Integer(2))
A3 = T33(poly(-2*(M*J(adv,2)).trace()),S.Integer(3))

# p_unit = (1/4) integral_0^1 exp(-2*h^2*s)*H(h^2,x) dh
H = poly(0)
g = G
k = 0
while not g.is_zero:
    dil = sum(c*q**sum(m)*S.prod(a**i for a,i in zip(X,m)) for m,c in g.terms())
    H += poly(dil*((1-q)/8)**k/S.factorial(k))
    g = sum((g.diff(a).diff(a) for a in X),S.Poly(0,*X,domain=S.QQ))
    k += 1
def DH(p,i):
    return p.diff(X[i])-poly(4*q*X[i])*p
HH = [[DH(DH(H,i),j) for j in range(3)] for i in range(3)]
def origin(p):
    return sum(c*q**l for (i,j,k,l),c in p.terms() if i+j+k==0)
check = S.Matrix(3,3,lambda i,j:S.integrate(origin(HH[i][j]).subs(q,h*h),(h,0,1))/4)
assert check == S.Matrix([[S.Rational(34,105), S.Rational(2,45), 0],
                          [S.Rational(2,45),S.Rational(4,105),0],[0,0,-S.Rational(38,105)]])
mix = sum((poly(M[i,j])*HH[i][j] for i in range(3) for j in range(3)),poly(0))
integrand = T33(-mix/ S.Integer(2) if False else mix.mul_ground(-S.Rational(1,2)),1+2*q)
A3pressure = S.simplify(S.integrate(S.apart(integrand.subs(q,h*h),h),(h,0,1)))
print("p_t33 coefficients for U^2 diffusion, U^3 advection, U^3 pressure:")
print(A2,A3,A3pressure)
print("pressure-interaction integrand in q=h^2:",integrand)
print("p_t33 at U=100:",S.simplify(100**2*A2+100**3*(A3+A3pressure)))
```
