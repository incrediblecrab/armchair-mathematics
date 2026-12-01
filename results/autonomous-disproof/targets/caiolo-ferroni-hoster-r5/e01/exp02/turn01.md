```python
from functools import cache
import sympy as sp

q, u = sp.symbols("q u")
one = sp.Poly(1, q, domain=sp.ZZ)
zero = one * 0
Q = one * q
types = [(j, e) for j in range(5) for e in range(3)]

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0:
        return one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

def count(J, E, j, e, m):
    if j > J or e > E:
        return zero
    return gaussian(J, j) * Q**((J-j)*e) * (m if (E,e) == (2,1) else 1)

def gamma(m):
    @cache
    def flags(J, E, mask):
        if not mask:
            return one
        r = mask.bit_length()
        return sum((count(J,E,j,e,m) * flags(j,e,mask ^ (1 << (r-1)))
                    for j,e in types if j+e == r and j <= J and e <= E), zero)
    beta = [flags(4,2,T) for T in range(32)]
    for bit in (1,2,4,8,16):
        for T in range(32):
            if T & bit:
                beta[T] -= beta[T ^ bit]
    return [sum((beta[31 ^ S] for S in range(16)
                 if not (S & (S << 1)) and S.bit_count() == k), zero)
            for k in range(3)]

a = gamma(2)
b = [v-w for v,w in zip(gamma(3), a)]
assert gamma(4) == [v+2*w for v,w in zip(a,b)]
for i in range(3):
    print("g", i, "= A + (m-2) B; A, B:", sp.factor(a[i].as_expr()), sp.factor(b[i].as_expr()))

c = [a[1]**2 - 4*a[0]*a[2],
     2*a[1]*b[1] - 4*(a[0]*b[2] + b[0]*a[2]),
     b[1]**2 - 4*b[0]*b[2]]
for i, p in enumerate(c):
    terms = sorted((d[0],int(v)) for d,v in p.terms())
    print("D coefficient of (m-2)^%d: q-valuation=%d; coefficients ascending after removing q-power:" %
          (i,terms[0][0]), [int(p.nth(k)) for k in range(terms[0][0],p.degree()+1)])
    shifted = sp.Poly(p.as_expr().subs(q,u+2), u)
    print("  after q=u+2: minimum coefficient", min(shifted.all_coeffs()), "constant", shifted.nth(0))

# Independent evaluation from the incidence definitions: each matrix entry
# sums the interval function over lower flats of fixed type in one upper flat.
for p,m in [(2,2),(2,3),(3,2),(3,3),(3,4),(5,4)]:
    z = sp.Matrix([[count(J,E,j,e,m).eval(p) for J,E in types] for j,e in types])
    d = lambda i,j: sum(types[j])-sum(types[i])
    g = [int((v+(m-2)*w).eval(p)) for v,w in zip(a,b)]
    for x in range(2,8):
        zr = sp.Matrix(15,15,lambda i,j: z[i,j]*x**d(i,j) if z[i,j] else 0)
        kr = zr.inv()*z
        red = sp.Matrix(15,15,lambda i,j: -1 if i==j else
                        (-1)**(d(i,j)%2)*kr[i,j]/(x-1))
        assert -red.inv()[0,14] == sum(g[k]*x**k*(1+x)**(5-2*k) for k in range(3))
    print("q,m =",p,m,"gamma =",g,"D =",g[1]**2-4*g[0]*g[2])
```
