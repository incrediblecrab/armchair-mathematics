```python
import sympy as S
from functools import cache
from math import prod, factorial
from collections import Counter

q,t,w = S.symbols("q t w")  # t=q^k, w=q^(r-1)
def Q(x): return (1-x)/(1-q)  # Q(q^a)=[a]
def A(m): return prod((1-t*q**i)/(1-q**(i+1)) for i in range(m))

B = (1-q**2*t**2)*(1-q**4*w*t)*(1-t)*(1-q**3)/(
    (1-q**3*t)*(1-q**3*w*t**2)*(1-q)*(1-q**2*t))
T = (1-t)*(1-q*w)/((1-q)*(1-w*t))
R = B*(A(1)**2/A(2)-1) + T*(A(2)**2-A(1)*A(3))/A(4) + 1-A(1)*A(2)/A(3)
removed = Q(q**2*t)*Q(w*t)*Q(q**3*w*t**2)
F = Q(q*w)*Q(q**3*w*t**2) + q*Q(q**2*w)*Q(w*t**2) - w*t*Q(q**3)
Fplus = q*Q(w)*Q(q**3*w*t**2) + Q(w*t) + q**3*w*t*Q(t) + q*Q(q**2*w)*Q(w*t**2)
for label, err in [("branching factorization", removed*R-q**2*Q(t/q)**2*F),
                   ("subtraction-free identity", F-Fplus)]:
    residual = S.cancel(err)
    print(label, "residual:", residual)
    assert residual == 0

def parts(n, bound):
    if not n:
        yield ()
    for i in range(1,min(n,bound)+1):
        for rest in parts(n-i,i):
            yield (i,)+rest

@cache
def pm(rho, target):
    if not rho:
        return int(not any(target))
    a = rho[0]
    return sum(pm(rho[1:], target[:i]+(h-a,)+target[i+1:])
               for i,h in enumerate(target) if h>=a)

# Independent check: orthogonalize monomials under (2.1), without branching.
for r in (1,2,3):
    n=2*r+3
    mu=(r+3,r)
    L=sorted(parts(n,n))
    idx=L.index(mu)
    mat=S.Matrix([[pm(rho,alpha) for alpha in L] for rho in L]).inv()
    for x,k in [(2,1),(2,2),(3,3)]:
        x=S.Integer(x)
        norm=[prod(a**m*factorial(m) for a,m in Counter(rho).items())*
              prod((1-x**a)/(1-x**(k*a)) for a in rho) for rho in L]
        G=(mat*S.diag(*norm)*mat.T)[:idx+1,:idx+1]
        lower=-G[:idx,:idx].inv()*G[:idx,idx]
        coeff=list(lower)+[1]
        def m(*alpha):
            return coeff[L.index(tuple(sorted((a for a in alpha if a),reverse=True)))]
        ratio=m(r+1,r+1,1)-m(r+2,r,1)-m(r+1,r+2)+m(r+3,r)
        expected=(q**2*Q(t/q)**2*Fplus/removed).subs({q:x,t:x**k,w:x**(r-1)})
        assert ratio==expected, (r,k,ratio,expected)
    print("independent scalar-product checks passed: r =",r,"; k = 1,2,3")
```
