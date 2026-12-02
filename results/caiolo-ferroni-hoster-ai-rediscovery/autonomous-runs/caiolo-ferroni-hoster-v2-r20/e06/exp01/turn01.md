```python
import sympy as s
from functools import cache

q, x, p = s.symbols("q x p", positive=True)
N, D1, D2, D3 = s.symbols("N D1 D2 D3")
D = (N, D1, D2, D3, 1)

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return s.expand(gaussian(n-1, k-1) + q**k * gaussian(n-1, k))

# From Definitions 2.4, 2.8, 3.1: H* = L^{-1} Z, where on a gap d,
# Z_d = (-x)^d and L_d = ( (-1)^d - x Z_d )/(1-x).
def L(d):
    return (-1)**d * sum(x**j for j in range(d+1))

# I[j]: bottom row of L^{-1} at one j-dimensional infinity subspace.
# T[j]: sum of that row over all occupied affine j-flats.
# Each occupied affine i-flat lies in [4-i choose j-i]_q affine j-flats,
# all occupied. Each affine j-flat contains [j choose i]_q infinity i-spaces.
I, T = [s.Integer(1)], []
for j in range(1, 5):
    I.append(-s.expand(sum(gaussian(j,i)*I[i]*L(j-i) for i in range(j))))
for j in range(5):
    from_infinity = D[j]*sum(gaussian(j,i)*I[i]*L(j+1-i) for i in range(j+1))
    from_affine = sum(gaussian(4-i,j-i)*T[i]*L(j-i) for i in range(j))
    T.append(-s.expand(from_infinity + from_affine))

H = s.Poly(sum(gaussian(4,i)*I[i]*(-x)**(5-i) + T[i]*(-x)**(4-i)
               for i in range(5)), x)
A = H.nth(0)
B = s.expand(H.nth(1) - 4*A)
C = s.expand(H.nth(2) - 6*A - 2*B)
assert H == s.Poly(A*(1+x)**4 + B*x*(1+x)**2 + C*x**2, x)
variables = (N, D1, D2, D3)
print("gamma coefficient rows; columns N,D1,D2,D3")
for g in (A,B,C):
    row = [s.factor(g.coeff(v)) for v in variables]
    print(row)
    assert s.expand(g - sum(v*c for v,c in zip(variables,row))) == 0

u, v, w = N*B.coeff(N), (D1+D3)*B.coeff(D1), D2*B.coeff(D2)
lower = s.factor(s.cancel(u*v/(A*C)))
assert s.expand(B**2 - 4*A*C*lower - (u-v)**2 - w*(2*u+2*v+w)) == 0
print("exact lower bound for B^2/(4AC):", s.expand(lower))

# Slabs of density p: p*q is the integral number of selected slices.
def slab(k):
    inside = gaussian(3,k)
    return inside*p*q*q**(3-k) + (gaussian(4,k)-inside)*q**(4-k)

sub = dict(zip(variables, (slab(k) for k in range(4))))
gs = [s.Poly(g.subs(sub), q) for g in (A,B,C)]
print("slab (degree in q, leading coefficient):", [(g.degree(),g.LC()) for g in gs])
aa, bb, cc = (g.as_expr() for g in gs)
limit_R = s.factor(gs[1].LC()**2/(4*gs[0].LC()*gs[2].LC()))
print("limiting R minus 2:", s.factor(limit_R-2))
half = s.factor((bb**2/(4*aa*cc)).subs(p,s.Rational(1,2)))
print("half-slab R:", half)
print("half-slab limit and first correction:",
      s.limit(half,q,s.oo), s.limit(q*(half-2),q,s.oo))
for Q in (2,4,8,16):
    print("half-slab Q =", Q, "gamma =",
          tuple(g.subs({q:Q,p:s.Rational(1,2)}) for g in (aa,bb,cc)),
          "R =", half.subs(q,Q))
```
