```python
import sympy as S
from math import comb, factorial

# In canonical coordinates for an isochronous center, psi is proportional
# to X^2+Y^2. Test the FULL quadratic ansatz for the observable s, not
# for psi. Rotate and scale these coordinates so that, on the radius r,
# s/s0 = 1 + 2r cos(theta) + r^2*(a+b cos(2theta)+h sin(2theta)).
# The canonical conjugate z is still unrestricted. The twist identity
# requires the circular mean of s0/s to equal 1/(1-d*r^2) exactly.
b,d,H = S.symbols("b d H", real=True)  # H = h^2
a = 2-d  # imposed by the r^2 coefficient
u,v = a+b,a-b

def residual(n):
    total = 0
    for j in range(n+1):  # j quadratic factors, 2n-2j linear factors
        for ell in range(j//2+1):  # 2ell factors of 2hXY
            for o in range(j-2*ell+1):  # o factors of vY^2
                p = j-2*ell-o
                k = o+ell
                mean = S.Rational(factorial(2*k)*factorial(2*n-2*k),
                                  4**n*factorial(k)*factorial(n-k)*factorial(n))
                total += ((-1)**j * comb(2*n-j,j) * comb(j,2*ell) *
                          comb(j-2*ell,o) * 2**(2*n-2*j+2*ell) * mean *
                          H**ell*u**p*v**o)
    return S.expand(total-d**n)

assert residual(1)==0
f2=residual(2)
h2=S.solve(f2,H)[0]
print("H forced by r^4:",S.factor(h2))
F={n:S.Poly(residual(n).subs(H,h2),b,d).clear_denoms()[1].primitive()[1].as_expr()
   for n in range(3,7)}
print("r^6 constraint:",S.factor(F[3]))
common=S.factor(S.gcd_list(list(F.values())))
print("common plane-curve factors:",common)
G={n:S.cancel(f/common) for n,f in F.items()}
elim=[S.resultant(G[3],G[n],b) for n in (4,5,6)]
g=S.factor(S.gcd_list(elim))
print("isolated branches must satisfy:",g)
if g!=0:
    for root in S.polys.polytools.ground_roots(g,d):
        bs=S.factor(S.gcd_list([f.subs(d,root) for f in G.values()]))
        print("d =",root,"requires",bs,"= 0")
        for bb in S.polys.polytools.ground_roots(bs,b) if bs!=0 else []:
            print("  b =",bb,"h^2 =",h2.subs({d:root,b:bb}))
print("known polar branch d=1,b=h=0 residuals:",
      [f.subs({b:0,d:1}) for f in F.values()])
```
