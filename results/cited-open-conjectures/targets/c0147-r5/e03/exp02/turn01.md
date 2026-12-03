```python
from functools import cache
from itertools import accumulate
from collections import Counter
from math import factorial, prod
import sympy as S

# Enumerate all 15 matchings symbolically on the entire parameter domain.
H, B, W = S.symbols("H B W", nonnegative=True)
h, b = H + 1, B + 1
v = 2*b + W
x = h + v
E = (x+5, x+4, v-b+3, b+2, 1, 0)

def matchings(I):
    if not I:
        yield ()
        return
    for j in I[1:]:
        for rest in matchings(tuple(i for i in I[1:] if i != j)):
            yield ((I[0], j),) + rest

survivors = []
for M in matchings(tuple(range(6))):
    offsets = [S.Poly(E[i]+E[j]-5-v, H, B, W) for i,j in M]
    if any(p.TC() < 0 and all(c <= 0 for c in p.coeffs()) for p in offsets):
        continue
    assert all(c >= 0 for p in offsets for c in p.coeffs())
    crossings = sum(i < k < j < l for i,j in M for k,l in M)
    survivors.append(((-1)**crossings, [(i+1,j+1) for i,j in M],
                      [p.as_expr() for p in offsets]))
assert len(survivors) == 2
print("Survivors (sign, pairs, row offsets; H=h-1):", survivors)

# Clear (1-q)^4 and use U=q^h, V=q^v as independent indeterminates.
q, U, V = S.symbols("q U V")
raw = ((1-q**5*U*V)*(1-q**3*U*V)*(1-q*U)**2
       - (1-q**4*U*V)**2*(1-U)*(1-q**2*U))
factored = U*(1-q)**2*(1-q**3*V)*(1-q**5*U**2*V)
print("Universal cleared identity residual:", S.expand(raw-factored))
assert S.expand(raw-factored) == 0

# Independent check for h=1,v=2,b=1 directly from the power-sum Gram
# matrix (2.1), without the matching extraction or the row formula.
mu, lam = (4,2,2), (3,3,1,1)
n = sum(mu)
def parts(n, cap):
    if not n:
        yield ()
    for a in range(min(n,cap), 0, -1):
        for p in parts(n-a, a):
            yield (a,)+p

P = list(parts(n,n))
L = [p for p in P if all(sum(p[:i]) <= sum(mu[:i]) for i in range(1,n+1))]
cells = [(i,j,a-j+2*(1+sum(t >= j for t in mu[i:])))
         for i,a in enumerate(mu,1) for j in range(1,a+1)]
D = sum(t-1 for i,j,t in cells)
scale = factorial(n)

@cache
def char(beta, rho):
    if not rho:
        return 1
    r = rho[0]
    ans = 0
    for i,a in enumerate(beta):
        t = a-r
        if t < 0 or t in beta:
            continue
        nb = tuple(sorted(beta[:i]+(t,)+beta[i+1:], reverse=True))
        ans += (-1)**sum(t < u < a for u in beta) * char(nb,rho[1:])
    return ans

C = [[char(tuple(a+len(p)-1-i for i,a in enumerate(p)), r) for r in P] for p in L]
weights = []
for r in P:
    z = prod(a**m*factorial(m) for a,m in Counter(r).items())
    w = [scale//z] + [0]*D
    for a in r:                         # divide by (1+q^a) as a power series
        for d in range(a,D+1):
            w[d] -= w[d-a]
    weights.append(w)

G = [[[sum(a*b*w[e] for a,b,w in zip(ci,cj,weights)) for e in range(D+1)]
      for cj in C] for ci in C]
N = len(L)
assert all(G[i][j][0] == scale*(i==j) for i in range(N) for j in range(N))

def qproduct(indices):
    f = [1]
    for a in indices:
        s = list(accumulate(f))
        f = [s[min(d,len(s)-1)] - (s[d-a] if d >= a else 0)
             for d in range(len(s)+a-1)]
    return f

# The leading Schur coefficient is the normalized cell product by (1.1).
# At each degree orthogonality determines every lower Schur coefficient.
F = [[0]*(D+1) for p in L]
F[L.index(mu)] = qproduct(t for i,j,t in cells)
for d in range(D+1):
    for j,p in enumerate(L):
        if p == mu:
            continue
        rhs = -sum(G[i][j][e]*F[i][d-e] for i in range(N) for e in range(1,d+1))
        assert rhs % scale == 0
        F[j][d] = rhs//scale

actual = F[L.index(lam)]
predicted = [0,0] + qproduct([2,2,4,5,8,9])
assert actual == predicted + [0]*(D+1-len(predicted))
print("Independent Gram result, ascending degrees 0 through", D, ":", actual)
print("F(1) =", sum(actual), "; negative coefficients =", sum(a < 0 for a in actual))
```
