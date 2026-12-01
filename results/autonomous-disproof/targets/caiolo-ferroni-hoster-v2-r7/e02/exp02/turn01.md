```python
import sympy as sp
from functools import cache
from math import prod

s, u, x = sp.symbols("s u x")
X = sp.symbols("X0:4")

# Theorem 4.9: split flags according to whether they use rank 4.
# X_j = sum_H [dim H choose j]_s - [2m choose j]_s, including j=0.
X0, X1, X2, X3 = X
p = s**2 + s + 1
flags = [X0, X1, X2, (s+1)*X2, X3, p*X3, p*X3, (s+1)*p*X3]
def beta(mask):
    return sum((-1)**((mask ^ j).bit_count()) * flags[j]
               for j in range(8) if (j & mask) == j)
a, b, c = map(sp.expand, (beta(7), beta(6)+beta(5)+beta(3), beta(2)))
L = sp.expand(2*s*b - 3*a - 3*s**2*c)
print("gamma:", (a, b, c))
print("coefficients of 2s b - 3a - 3s^2 c:", [sp.factor(L.coeff(v)) for v in X])

# T_j = sum_H [dim H choose j]_s. For dim H >= 4, T1 <= T3
# and T2 <= (s+1)T3 by Gaussian-binomial ratios.
# Each 3-space lies in > s^m hyperplanes: divide the number of ambient
# 4-spaces through it by the maximum number in one hyperplane through it.
# Hence T3 <= (1+s^(-m))X3 <= (1+s^(-2))X3.
cost = sp.expand(-L.coeff(X1) - (s+1)*L.coeff(X2))
slack = sp.expand(s**2 * (L.coeff(X3) - (1+s**-2)*cost))
shifted = sp.Poly(slack.subs(s,u+2),u)
print("s^2 times remaining X3 coefficient, shifted at s=2:", shifted.as_expr())
assert min(shifted.all_coeffs()) > 0

def N(q,k,j):
    return prod(q**k-q**i for i in range(j)) // prod(q**j-q**i for i in range(j))

# Independent computation from the defining incidence inverse:
# F*=A^{-1}, H*=F*B, A_d=(-1)^d(1+...+x^d), B_d=(-x)^d.
def direct(q,m,K):
    A = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(6)]
    F = [sp.Integer(1)]
    def lower(k,d):
        return sp.expand(-sum(N(q,k,i)*F[i]*A[d-i] for i in range(d)))
    for d in range(1,4):
        F.append(lower(d,d))
    ordinary = N(q,2*m,4) - K*N(q,m,4)
    layers = [(i,N(q,2*m,i),F[i]) for i in range(4)]
    layers += [(4,K,lower(m,4)), (4,ordinary,lower(4,4))]
    return sp.Poly(sum(n*f*((-x)**(5-i)-A[5-i]) for i,n,f in layers),x)

q, m = 2, 5
Q = q**m
K = Q**4-Q**3  # lambda=1
ordinary = N(q,2*m,4)-K*N(q,m,4)
vals = {s:q, **dict(zip(X,[K*N(q,m,j)+ordinary*N(q,4,j)-N(q,2*m,j)
                           for j in range(4)]))}
aa, bb, cc = [z.subs(vals) for z in (a,b,c)]
H = direct(q,m,K)
assert H == sp.Poly(aa*(1+x)**4 + bb*x*(1+x)**2 + cc*x**2,x)
print("s,m,K,ordinary:",q,m,K,ordinary)
print("gamma:",(aa,bb,cc),"H* ascending:",H.all_coeffs()[::-1])
print("gamma discriminant:",bb**2-4*aa*cc,"R:",bb**2/(4*aa*cc))

# Is the resulting uniform bound R > 9/4 sharp within this family?
# Test m=5, K=0 symbolically, with s unbounded.
@cache
def gaussian(k,j):
    if j == 0: return sp.Integer(1)
    if j > k: return sp.Integer(0)
    return sp.expand(gaussian(k-1,j-1)+s**j*gaussian(k-1,j))
sub = {X[j]:gaussian(10,4)*gaussian(4,j)-gaussian(10,j) for j in range(4)}
G = [sp.Poly(z.subs(sub),s) for z in (a,b,c)]
print("m=5,K=0 leading (degree,coefficient):",[(z.degree(),z.LC()) for z in G])
assert 2*G[1].degree() == G[0].degree()+G[2].degree()
print("exact limiting R:",G[1].LC()**2/(4*G[0].LC()*G[2].LC()))
```
