```python
import sympy as S
from math import prod

q,t,w = S.symbols("q t w")  # w=q^(r-1)
def A(m):
    return prod((1-t*q**j)/(1-q**(j+1)) for j in range(m))

# Strip ending in row 1 or row 2, respectively. Within each
# constant-leg segment the product of b_nu/b_mu telescopes.
B = (1-q**2*t**2)*(1-q**4*w*t)*(1-t)*(1-q**3) / (
    (1-q**3*t)*(1-q**3*w*t**2)*(1-q)*(1-q**2*t))
T = (1-t)*(1-q*w)/((1-q)*(1-w*t))
M21 = B*A(1)**2/A(2) + T*A(2)**2/A(4)
M11 = B + T*A(1)*A(3)/A(4)
M20 = A(1)*A(2)/A(3)
R = S.factor(M21 + 1 - M11 - M20)
print("C/H:", R)
print("row 1 minus j=0 correction:", S.factor(B*(A(1)**2/A(2)-1) + 1-M20))
print("row 2 contribution:", S.factor(T*(A(2)**2-A(1)*A(3))/A(4)))
print("at k=2:", S.factor(R.subs(t,q**2)))

def exponents(r,k):
    return ([r+3-j+k*(1+(j<=r)) for j in range(1,r+4)]
            + [r-j+k for j in range(1,r+1)])
def coefficients(r,k):
    E=exponents(r,k)
    z=S.factor(R.subs({w:q**(r-1),t:q**k}))
    N,D=S.fraction(z)
    p=S.Poly(N,q)
    for e in E:
        p *= S.Poly.from_list([1]*e,gens=q)
    p=p.exquo(S.Poly(D,q))
    return [int(p.nth(i)) for i in range(sum(e-1 for e in E)+1)]
for r,k in [(1,1),(1,2),(2,2),(4,2),(4,3),(7,4)]:
    c=coefficients(r,k)
    supp=[i for i,x in enumerate(c) if x]
    print("r,k,D, support, min on support, C(1):", r,k,len(c)-1,
          (min(supp),max(supp),len(supp)) if supp else None,
          min((c[i] for i in supp),default=None),sum(c))
    if (r,k)==(1,2): print("example coefficients low degree first:", c)
```

