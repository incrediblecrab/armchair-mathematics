```python
import sympy as S
from itertools import product

x,y,z = X = S.symbols("x y z", real=True)
V = S.Matrix(X)
s = V.dot(V)
B = S.Matrix([[0,-1,0],[1,-1,0],[0,0,1]])
def D(p,j,b):  # polynomial part of exp(b*s) * d_j(exp(-b*s)*p)
    return S.expand(S.diff(p,X[j])-2*b*X[j]*p)
def J(v,b):
    return S.Matrix(3,3,lambda i,j:D(v[i],j,b))
def lap(p,b):
    return S.expand(sum(D(D(p,j,b),j,b) for j in range(3)))
def curl(v,b):
    M=J(v,b)
    return S.Matrix([M[2,1]-M[1,2],M[0,2]-M[2,0],M[1,0]-M[0,1]]).applyfunc(S.expand)
def at0(p):
    return p.subs(dict.fromkeys(X,0))

P=curl((B*V).cross(V)/3,1)
assert (P-(1-2*s/3)*B*V-S.Rational(2,3)*V*V.dot(B*V)).applyfunc(S.expand)==S.zeros(3,1)
M=J(P,1)
assert S.expand(M.trace())==0 and at0(M)==B
Q=curl(P,1)
L=Q.applyfunc(lambda p:lap(p,1))
N=(M*Q-J(Q,1)*P).applyfunc(S.expand)
print("W,a,lap(W),lap(a),lap^2(W),lap(N_3), for unit amplitude:",
      at0(Q[2]),at0(M[2,2]),at0(L[2]),at0(lap(M[2,2],1)),
      at0(lap(L[2],1)),at0(lap(N[2],2)))

G=S.Poly((M*M).trace(),*X)
def avg(m):
    if any(k%2 for k in m): return S.S.Zero
    return S.prod(S.factorial2(k-1) for k in m)/S.factorial2(sum(m)+1)
def angular(i,j):
    coeff={}
    for m,c in G.terms():
        d=sum(m)
        ext=tuple(k+int(a==i)+int(a==j) for a,k in enumerate(m))
        coeff[d]=coeff.get(d,0)+c*(3*avg(ext)-int(i==j)*avg(m))
    return {d:c for d,c in coeff.items() if c}
def hess(i,j):
    a=angular(i,j)
    assert 0 not in a
    return (sum(c*S.gamma(S.Rational(d,2))/(2*2**(d//2)) for d,c in a.items())
            -int(i==j)*at0(G.as_expr())/3)
H=S.Matrix(3,3,hess)
print("angular p33 by degree in r:",angular(2,2))
print("p Hessian / U^2:",H)

U=S.symbols("U", positive=True)
W=U*at0(Q[2]); a=U*at0(M[2,2])
Wp=U*at0(L[2])+U**2*at0(N[2])
ap=U*at0(lap(M[2,2],1))-U**2*((B*B)[2,2]+H[2,2])
Wpp=ap*W+a*Wp+U*at0(lap(L[2],1))+U**2*at0(lap(N[2],2))
R=S.factor(Wp/W**2)
Rp=S.factor(Wpp/W**2-2*Wp**2/W**3)
print("R(0), R'(0):",R,Rp)
print("at U=100:",R.subs(U,100),Rp.subs(U,100))
```
