```python
import sympy as s
from math import comb

a,b,c,d,h,e,f,w,z,y = s.symbols("a b c d h e f w z y")
X,Y = b+h,d+h
F = X*Y+a*c
U = e*X+a*(1+b)
V = (1+b)*(b*Y+a*c)+c*e*h
def prime(P):
    return P.xreplace({a:c,c:a,b:d,d:b,e:f,f:e})

# Split by e,f first. After extracting a monomial, only w=ac remains.
G = [b*Y+w, b*X*Y+w*(b+2*h), h*X]
L = [Y, X*Y, h*X]
mon = [a,1,c]
for E in range(3):
    side = s.expand(U*V).coeff(e,E)
    model = mon[E]*(1+b)**(2-E)*G[E].subs(w,a*c)
    assert s.expand(side-model)==0
    assert s.expand(prime(side)-prime(model))==0
    linear = b*(1+z)+(E+1)*h*z if E<2 else 1
    assert s.expand(G[E].subs(w,X*Y*z)-L[E]*linear)==0
assert F.subs(a*c,X*Y*z).expand() == (X*Y*(1+z)).expand()
print("All three side identities and their reflections verified.")
print("G_E(w=XYz) = L_E times b(1+z)+(E+1)hz for E=0,1; times 1 for E=2.")

# After removing (XY)^(N-k)*L_E*L'_J, the only nontrivial
# polynomial is the coefficient of z^k in this product of <=2 factors.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
for E in range(3):
    for J in range(3):
        pairs = ([(b,E+1)] if E<2 else [])+([(d,J+1)] if J<2 else [])
        m=len(pairs)
        for N in range(6):
            n=N+m
            poly=s.Poly((1+z)**N*s.prod(v*(1+z)+u*h*z for v,u in pairs),z)
            for k in range(n+1):
                if m==0:
                    core=C(n,k)
                elif m==1:
                    v,u=pairs[0]
                    core=C(n,k)*v+C(n-1,k-1)*u*h
                else:
                    u,v=E+1,J+1
                    core=(C(n,k)*b*d+C(n-1,k-1)*(u*d+v*b)*h
                          +C(n-2,k-2)*u*v*h**2)
                assert s.expand(poly.nth(k)-core)==0
print("Coefficient cores verified at every k for N=0..5 and every (E,J).")

# General k: compute the determinant certificate for the quadratic core.
n,k,u,v,r=s.symbols("n k u v r")
p=k/n
q=k*(k-1)/(n*(n-1))
r2=s.factor(u*v*(p*p-q))
assert s.simplify(r2-u*v*k*(n-k)/(n**2*(n-1)))==0
D=s.diag(b,d)+h*s.Matrix([[u*p,r],[r,v*p]])
assert s.simplify(D.det().subs(r**2,r2)-(b*d+p*h*(u*d+v*b)+q*u*v*h**2))==0
print("Normalized core = det(diag(b,d) + h*S).")
print("S diagonal:",u*p,v*p,"; off-diagonal squared:",r2,"; det(S):",s.factor(u*v*p*p-r2))
print("Thus S is PSD for integer 0<=k<=n, n>=2. Powers of X,Y, even negative,")
print("are nonvanishing on upper half-planes. Homogenizing the two remaining")
print("factors gives (y+b)^(2-E)*(y+d)^(2-J), also upper-half-plane nonvanishing.")

# Exact central ray: N=2l, cleared A=C=1,E=J=0,D=l+2,H=N+2,
# B=l+t. Then k=0 and the base after removing ac*b*d is (XY)^(N+1).
l=s.symbols("l",integer=True,positive=True)
rho=l/(l+2)
ray=s.Poly((1+z)**2*(rho+2*z+rho*z**2),z)
ratio=s.factor((ray.nth(2)/ray.nth(1))**2)
for ell in (1,2,6,12,18,100):
    M=2*ell+1
    coeff=[sum(C(2,i)*C(2,t-i)*C(M,ell-1+t-i)*C(M,ell+1-t+i)
               for i in range(3)) for t in range(5)]
    assert all(ray.nth(t).subs(l,ell)*C(M,ell)**2==coeff[t] for t in range(5))
print("Central b-ray, divided by binom(2l+1,l)^2:",[s.factor(ray.nth(t)) for t in range(5)])
print("Middle ratio:",ratio,"limit:",s.limit(ratio,l,s.oo))
```
