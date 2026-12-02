```python
import sympy as s
from functools import cache

q, n, x, u = s.symbols("q n x u")
r = 5

@cache
def gaussian(d, k):
    if k < 0 or k > d:
        return 0
    if k == 0 or k == d:
        return 1
    return s.expand(gaussian(d-1, k-1) + q**k * gaussian(d-1, k))

# Upper interval counts depend only on the starting rank: every ambient
# flat of rank >= 2 is spanned. Thus ordinary matrix products compute
# rank-aggregated incidence convolution, including for the bottom row.
Z = s.Matrix(r+1, r+1, lambda i,j: n if (i,j)==(0,1) else gaussian(r-i,j-i))
mu = Z.inv().applyfunc(s.expand)
mu_rev = s.Matrix(r+1,r+1,lambda i,j: mu[i,j]*x**(j-i) if i<=j else 0)
chi_rev = mu_rev * Z
H = [None]*r + [s.Integer(1)]
for i in reversed(range(r)):
    terms = []
    for j in range(i+1,r+1):
        K, rem = s.div((-1)**(j-i)*chi_rev[i,j], x-1, x)
        assert rem == 0
        terms.append(K*H[j])
    H[i] = s.expand(sum(terms))

P = s.Poly(H[0],x)
A = P.nth(0)
B = s.expand(P.nth(1)-4*A)
C = s.expand(P.nth(2)-6*A-2*B)
assert s.expand(H[0]-A*(1+x)**4-B*x*(1+x)**2-C*x**2) == 0

D = gaussian(4,1)
N = gaussian(5,1)
a = s.factor(s.diff(A,n))
b = s.factor(s.diff(B,n))
h = s.factor(B.subs(n,D))
assert s.expand(A-a*(n-D)) == s.expand(B-b*(n-D)-h) == 0
assert not C.has(n)
print("u=n-D; A=a*u, B=b*u+h. Factored a,b,h,C:")
print(*(s.factor(v) for v in (a,b,h,C)), sep="\n")
print("b*h - a*C =",s.factor(b*h-a*C))
print("b*h - 2*a*C =",s.factor(b*h-2*a*C))
# Delta = (b*u-h)^2 + 4*u*(b*h-a*C).
assert s.expand((B**2-4*A*C).subs(n,D+u)-(b*u-h)**2-4*u*(b*h-a*C)) == 0
print("coefficients of b*h-a*C, low degree first:",
      list(reversed(s.Poly(b*h-a*C,q).all_coeffs())))
half = (N-1)/2
print("twice surplus of available non-coordinate points at half, q=8+t:",
      s.Poly((2*(q-1)**4-N-1).subs(q,8+u),u).all_coeffs())
print("half-density Delta leading term:",
      s.LT(s.Poly((B**2-4*A*C).subs(n,half),q).as_expr(),q))
print("half-density limiting ratio:",s.limit((B**2/(4*A*C)).subs(n,half),q,s.oo))
for Q in (8,11,101):
    NN=int(N.subs(q,Q))
    nn=NN//2
    v={q:Q,n:nn}
    aa,bb,cc=[int(f.subs(v)) for f in (A,B,C)]
    print("q,N,mandatory,n,A,B,C,Delta:",Q,NN,NN-(Q-1)**4,nn,aa,bb,cc,bb*bb-4*aa*cc)
```
