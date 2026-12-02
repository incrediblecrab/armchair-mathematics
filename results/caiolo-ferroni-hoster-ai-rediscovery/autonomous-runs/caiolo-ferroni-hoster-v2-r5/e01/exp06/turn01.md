```python
from itertools import product
from math import comb, prod
from functools import cache
import sympy as sp

K = (3, 3, 2, 2)
def capacity(S):
    k = S.bit_count()
    v = 0 if k == 0 else 2 if k == 1 else 3 if k == 2 and S != 12 else 4
    return v + (S & 3).bit_count()

assert all(capacity(i) + capacity(j) >= capacity(i | j) + capacity(i & j)
           for i, j in product(range(16), repeat=2))

@cache
def rank(u):
    return min(capacity(S) + sum(z for i, z in enumerate(u) if not S >> i & 1)
               for S in range(16))

# Code a full block by its singleton capacity. Above that capacity
# the minimum defining rank is unchanged: a minimizing S can include the block.
types = sorted((u for u in product(*(range(k+1) for k in K))
                if all(rank(u[:i] + (z+1,) + u[i+1:]) > rank(u)
                       for i, z in enumerate(u) if z < K[i])), key=rank)
r = list(map(rank, types))
assert types[0] == (0,0,0,0) and types[-1] == K and r[-1] == 6
print("flat types by rank:", [r.count(i) for i in range(7)])
lower = [[j for j in range(1, h) if all(a <= b for a,b in zip(types[j],u))]
         for h,u in enumerate(types)]

@cache
def gamma(m,n):
    sizes = (m,m,n,n)
    flags = []
    for h,u in enumerate(types):
        f = {0: 1}
        for j in lower[h]:
            w = types[j]
            mult = prod(comb(sizes[i] if z == K[i] else z, y)
                        for i,(y,z) in enumerate(zip(w,u)) if y < K[i])
            bit = 1 << (r[j]-1)
            for mask, val in flags[j].items():
                f[mask | bit] = f.get(mask | bit, 0) + mult*val
        flags.append(f)
    beta = [flags[-1].get(mask,0) for mask in range(32)]
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    return tuple(sum(beta[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == k)
                 for k in range(3))

# Along a chain, each block goes from full to partial at most once.
# Only this transition introduces a size-dependent binomial coefficient.
# Thus every flag count, and hence each gamma coefficient, has bidegree <= (4,2).
M,N = sp.symbols("M N")  # m-4, n-4
def newton_basis(X,i):
    return prod(X-k for k in range(i)) / sp.Integer(sp.factorial(i))
def interpolate(k):
    return sp.Poly(sum(newton_basis(M,i)*newton_basis(N,j) *
                       sum((-1)**(i+j-p-q)*comb(i,p)*comb(j,q)*gamma(4+p,4+q)[k]
                           for p in range(i+1) for q in range(j+1))
                       for i in range(5) for j in range(3)), M,N,domain=sp.QQ)

a,b,c = map(interpolate,range(3))
D = b*b-4*a*c
for m,n in [(4,4),(4,20),(20,4),(17,31),(100,100)]:
    triple = gamma(m,n)
    assert triple == tuple(p.eval({M:m-4,N:n-4}) for p in (a,b,c))
    A,B,C = triple
    print((m,n), "gamma", triple, "discriminant", B*B-4*A*C)

def summary(p):
    return (p.degree_list(),len(p.terms()),min(p.coeffs()),p.coeff_monomial(1))
print("shifted polynomials (bidegrees, nonzero count, min nonzero coeff, constant):")
for name,p in zip("abcD",(a,b,c,D)):
    print(name,summary(p))

# Look for a common negative test point -1/d; this can give a smaller
# whole-quadrant certificate than printing the discriminant polynomial.
for d in range(1,65):
    p = d*b-d*d*a-c
    if min(p.coeffs()) > 0 and p.coeff_monomial(1) > 0:
        den, q = p.clear_denoms(convert=True)
        print("common separator -1/d, d =",d,"; matrix for",den,"*(d*b-d^2*a-c)")
        print([[int(q.coeff_monomial(M**i*N**j)) for j in range(3)] for i in range(5)])
        break
else:
    if min(D.coeffs()) < 0:
        for m in (4,5,6,8,12,24,64,256):
            p = sp.Poly(D.as_expr().subs(M,m-4),N)
            print("m =",m,"isolated roots in n-4 >= 0:",p.intervals(inf=0,eps=sp.Rational(1,100)))
```
