```python
from functools import cache
from itertools import pairwise
from math import comb
import sympy as sp

y = sp.Symbol("y")
def poly(v):
    return sp.Poly(v, y, domain=sp.QQ)
O, I, Y = map(poly, (0, 1, y))

# Exact orientation test: g/f maps the open upper half-plane into its closure.
# In the Euclidean continued fraction, each affine quotient must have
# nonnegative slope; inversion of the strictly proper part uses -1/z.
def pick(f, g):
    while True:
        quo, rem = g.div(f)
        if quo.degree() > 1 or quo.nth(1) < 0:
            return False
        if rem.is_zero:
            return True
        g, f = -f, rem.primitive()[1]

@cache
def gb(n,k,q):
    if k == 0 or k == n:
        return 1
    return gb(n-1,k-1,q) + q**k * gb(n-1,k,q)

# Literal incidence-algebra definitions, projecting to rank-row sums.
# All upper intervals above nonbottom flats are full subspace lattices.
def check_definitions(r,q,m,g):
    Z = [[gb(r-i,j-i,q) if j>=i else 0 for j in range(r+1)]
         for i in range(r+1)]
    Z[0][1] -= (q-m)**(r-1)
    mu = [[int(i==j) for j in range(r+1)] for i in range(r+1)]
    for i in reversed(range(r)):
        for j in range(i+1,r+1):
            mu[i][j] = -sum(Z[i][k]*mu[k][j] for k in range(i+1,j+1))
    for x in [0,*range(2,r+1)]:  # r evaluations determine degree <= r-1
        H = [0]*r+[1]
        for i in reversed(range(r)):
            for j in range(i+1,r+1):
                revchi = sum(mu[i][k]*x**(k-i)*Z[k][j] for k in range(i,j+1))
                bar, rem = divmod((-1)**(j-i)*revchi,x-1)
                assert rem == 0
                H[i] += bar*H[j]
        assert H[0] == sum(int(g.nth(k))*x**k*(1+x)**(r-1-2*k)
                           for k in range((r-1)//2+1))

pairs = cases = 0
for q in (2,3,8):
    # F = all allowed permutations; U = those starting with an ascent.
    # Weights are q^(binom(r,2)-inv), and the last descent is forbidden.
    F = U = [q*I,O]  # rank 2
    for r in range(3,14):
        old = sum(F,O)
        a = [q**(r-1-i)*sum(F[i:],O) for i in range(r)]
        b = [q**(r-1-i)*Y*sum(U[:i],O) for i in range(r)]
        F, U = [p+h for p,h in zip(a,b)], a
        full = sum(F,O)
        assert F[0] == q**(r-1)*old
        # The sector invariant to induct on: arguments of nonzero U_i,
        # followed by those of F_i-U_i, increase across a sector of width
        # <= arg(y); the arguments of F_i are nondecreasing as well.
        for seq in (a+b, F):
            seq = [p for p in seq if not p.is_zero]
            for f,g in pairwise(seq + [Y*seq[0]]):
                assert pick(f,g), (r,q,f,g)
                pairs += 1
        for m in range(1,q+1):
            g = full - (q-m)**(r-1)*old
            check_definitions(r,q,m,g)
            sq = g.sqf_part()
            assert g.nth(0)>0 and sq.count_roots(-sp.oo,0) == sq.degree()
            cases += 1
print("Exact oriented interlacing checks:",pairs)
print("Whole-polynomial kernel-inversion and negative-root checks:",cases)
```
