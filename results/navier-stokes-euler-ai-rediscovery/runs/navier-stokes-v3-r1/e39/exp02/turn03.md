```python
import sympy as S
from collections import defaultdict
from functools import lru_cache

x,y,z,q,b = S.symbols("x y z q b", real=True)
X = (x,y,z)
V = S.Matrix(X)
B = S.Matrix([[0,-1,0],[1,-1,0],[0,0,1]])
s = V.dot(V)
P = (1-2*s/3)*B*V + S.Rational(2,3)*V*V.dot(B*V)
def D(p,j,c):
    return S.expand(S.diff(p,X[j])-2*c*X[j]*p)
def J(v,c):
    return S.Matrix(3,3,lambda i,j:D(v[i],j,c))
def lap(p,c):
    return S.expand(sum(D(D(p,j,c),j,c) for j in range(3)))
M = J(P,1)
G = S.Poly((M*M).trace(),*X,domain=S.QQ)
d = P.applyfunc(lambda p:lap(p,1))
adv = (M*P).applyfunc(S.expand)
def poly(p):
    return S.Poly(p,*X,q,domain=S.QQ)
@lru_cache(None)
def avg(m):
    if any(k%2 for k in m): return S.S.Zero
    return S.prod(S.factorial2(k-1) for k in m)/S.factorial2(sum(m)+1)
def T33(p,c):
    out = defaultdict(int)
    for (i,j,k,l),a in p.terms():
        n=i+j+k
        if n==0:
            out[0,l] -= a/3
        elif n%2==0:
            w=3*avg((i,j,k+2))-avg((i,j,k))
            out[n//2,l] += a*w*S.factorial(n//2-1)/2
    return S.factor(sum(a*q**l/c**k for (k,l),a in out.items() if a))
A2 = T33(poly(2*(M*J(d,1)).trace()),S.Integer(2))
A3 = T33(poly(-2*(M*J(adv,2)).trace()),S.Integer(3))

# p/U² = integral_0^1 exp(-2*q*s)*H(q,x) dh / 4, q=h².
H = poly(0)
g = G
k = 0
while not g.is_zero:
    dil = sum(a*q**sum(m)*S.prod(t**i for t,i in zip(X,m)) for m,a in g.terms())
    H += poly(dil*((1-q)/8)**k/S.factorial(k))
    g = sum((g.diff(t).diff(t) for t in X),S.Poly(0,*X,domain=S.QQ))
    k += 1
def DH(p,i):
    return p.diff(X[i])-poly(4*q*X[i])*p
HH = [[DH(DH(H,i),j) for j in range(3)] for i in range(3)]
def pressure_jet(p,maxdeg):
    return sum((a*x**i*y**j*z**k/(4*(2*l+1))
                for (i,j,k,l),a in p.terms() if i+j+k<=maxdeg), S.S.Zero)
check = S.Matrix(3,3,lambda i,j:pressure_jet(HH[i][j],0))
assert check == S.Matrix([[S.Rational(34,105), S.Rational(2,45), 0],
                          [S.Rational(2,45),S.Rational(4,105),0],[0,0,-S.Rational(38,105)]])
jet4 = pressure_jet(H*poly(1-2*q*s+2*q*q*s*s),4)
res = S.Poly(sum(S.diff(jet4,t,2) for t in X) + G.as_expr()*(1-2*s),*X)
assert all(sum(m)>2 for m,a in res.terms() if a)
print("Taylor polynomial of p/U² through degree 4:", jet4)

mix = sum((poly(M[i,j])*HH[i][j] for i in range(3) for j in range(3)),poly(0))
integrand = T33(mix.mul_ground(-S.Rational(1,2)),1+2*q)

# Integrate the resulting Laurent polynomial in b=1+2*h² exactly.
@lru_cache(None)
def moment(k):
    if k>=0:
        return sum(S.binomial(k,j)*2**j/(2*j+1) for j in range(k+1))
    if k==-1:
        return S.atan(S.sqrt(2))/S.sqrt(2)
    m=-k
    return (3**(1-m) if False else S.Rational(1,3**(m-1)))/(2*(m-1)) + S.Rational(2*m-3,2*m-2)*moment(k+1)
laurent = S.expand(S.cancel(integrand.subs(q,(b-1)/2)))
A3p = S.S.Zero
for term in S.Add.make_args(laurent):
    c,k = term.as_coeff_exponent(b)
    assert c.is_Rational and k.is_Integer
    A3p += c*moment(int(k))
A3p = S.simplify(A3p)
print("p_t33 coefficients for U² diffusion, U³ advection, U³ pressure:", A2,A3,A3p)
print("p_t33 at U=100:", S.simplify(100**2*A2+100**3*(A3+A3p)))
```
