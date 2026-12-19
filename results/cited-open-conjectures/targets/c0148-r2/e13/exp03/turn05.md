```python
from math import comb, prod
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# One symbolic check for all a>=3, H>=1, including coincident corners at a=3.
# X=q^a, Y=q^H; use the polynomial ring, without sampling or division.
R, q, X, Y = ring("q,X,Y", ZZ)
one, zero = R.one, R.zero

# Write e_j for e_j(1,q,...,q^(a+H-1)).
# short[j]=C*e_j, using e_(j+1)/e_j=(q^j-XY)/(1-q^(j+1)).
C = prod(1-q**j for j in range(1,4))
short = [prod(q**i-X*Y for i in range(j)) *
         prod(1-q**i for i in range(j+1,4)) for j in range(4)]

# long[j] = e_(a-3+j) * common_denominator / e_(a-3).
P = [X*(1-Y*q**(-t)) for t in range(-3,1)]
Q = [q**(-t)-X*q for t in range(-3,1)]
long = [prod(P[:j])*prod(Q[j:]) for j in range(5)]

# E_m=e_m[(1+z)(1+q+...+q^(h-1))], truncated at z^2.
# B_p=[z^p](E_(a-1)*(E_2*E_1-E_3)-E_a*E_1^2+E_(a+1)*E_1)
# by dual Jacobi-Trudi for lambda=(a-1,2,1).
def mul(v,w):
    return [sum((v[j]*w[k-j] for j in range(k+1)),zero) for k in range(3)]

def small(m):
    return [short[m-j]*short[j] if j<=m else zero for j in range(3)]

def large(offset):
    return [long[offset-j]*short[j] for j in range(3)]

e1, e2, e3 = (small(m) for m in (1,2,3))
minor = [u-C**2*v for u,v in zip(mul(e2,e1),e3)]
b = [u-v+C**2*w for u,v,w in zip(
    mul(large(2),minor), mul(large(3),mul(e1,e1)), mul(large(4),e1))]
assert all(b)

# V, n1, n2 are U0,U1,U2 divided by the same factor from (5.1).
V = (1-X*q**2)*(q-X)*(1-X*Y)*(1-X*Y*q)
n1 = X*q*(1-X)*(1-Y)*(1-q**2)*(1-X*Y)
n2 = X**2*(1-q**2)*(1-Y)*(1-Y*q)*(1-q)
rp = (1-q**2)*(1-q**3)*(1-X*q)*(1-X*Y**2*q**2)**2
rq = (1-Y*q**2)*(1-Y*q**3)*(1-X*q**2)*(1-X*Y*q)*(1-X*Y*q**2)
residual = (V*b[0]-n1*b[1]+n2*b[2])*rq - V*b[0]*rp
assert residual == zero
print("Generic Jacobi-Trudi residual in ZZ[q,X,Y]:", residual)

# In U0*B0 the hook lengths of lambda are a+1,a-1,1..a-3,3,1,1.
# Cancel these and rq against the hook-content numerators.
# This leaves a product, not just a positive value at q=1.
from collections import Counter
def product_check(a,H):
    h = a+H
    c = Counter([a+2,h,h+1])                  # U0
    c.update(range(1,a))
    c.update(range(H+2,h+1))                  # numerators of B0
    c.update([h+1,h,h+2])
    c.subtract([a+1,a-1,3,1,1])               # hooks
    c.subtract(range(1,a-2))
    c.update([2,3,a+1,a+2*H+2,a+2*H+2])      # rp/rq in q-integers
    c.subtract([H+2,H+3,a+2,h+1,h+2])
    expected = Counter([2,a-2,h,h,h+1,a+2*H+2,a+2*H+2])
    expected.update(range(H+4,h+1))
    c.pop(1,None)
    expected.pop(1,None)
    assert c == expected
    return expected

for a in range(3,61):
    for H in range(1,31):
        product_check(a,H)
print("f = q^(binom(a-1,2)+1) [2][a-2][h]^2[h+1][a+2H+2]^2 * prod_{i=H+4}^h [i]")
for a,H in [(3,1),(4,1),(5,1)]:
    poly = [1]
    for k,m in product_check(a,H).items():
        for _ in range(m):
            old = poly
            poly = [sum(old[max(0,i-k+1):i+1]) for i in range(len(old)+k-1)]
    lo = comb(a-1,2)+1
    D = (a+H)*(a+4)+comb(a,2)+1-(a+2)
    assert 2*lo+len(poly)-1 == D
    print("(a,H,d,coefficient,support) =", (a,H,D//2,poly[D//2-lo],(lo,D-lo)))
```
