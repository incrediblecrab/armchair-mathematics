```python
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)
zero, one = R.zero, R.one
Q, S = sp.symbols("q s")

@cache
def gaussian(side, n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    t = (q, s)[side]
    return gaussian(side, n-1, k-1) + t**k * gaussian(side, n-1, k)

def count(side, n, parent_bit, k, child_bit):
    if not parent_bit:
        return zero if child_bit else gaussian(side, n, k)
    if child_bit:
        return gaussian(side, n-1, k-1)
    return (q, s)[side]**k * gaussian(side, n-1, k)

def rank(T):
    i, j, e = T
    return i+j-e

types = sorted(
    [(i,j,0) for i in range(3) for j in range(4)] +
    [(i,j,1) for i in range(1,4) for j in range(1,5) if (i,j) != (1,1)],
    key=lambda T: (rank(T), T)
)
n = len(types)
r = list(map(rank, types))
assert n == 23 and (r[0],r[-1]) == (0,6)

# Entry (a,b) sums over all children of type a in one fixed parent of type b.
# In this orientation ordinary matrix multiplication implements convolution.
Z = [[count(0,i,e,k,f)*count(1,j,e,l,f) for i,j,e in types]
     for k,l,f in types]
assert all(Z[a][a] == one for a in range(n))
assert all(not Z[a][b] for a in range(n) for b in range(n)
           if a != b and r[a] >= r[b])

mu = [[zero for _ in types] for _ in types]
for a in range(n):
    mu[a][a] = one
    for b in range(a+1,n):
        mu[a][b] = -sum((mu[a][c]*Z[c][b] for c in range(a,b)), zero)

# Compute the bottom row of H* from H* bar(K) = -I.
# K_ab = (-1)^d sum_c x^(r[c]-r[a]) mu_ac Z_cb.
# Off-diagonal division by x-1 is negated cumulative summation.
H = [[zero for _ in range(6)] for _ in types]
H[0][0] = one
for b in range(1,n):
    for a in range(b):
        if not Z[a][b]:
            continue
        d = r[b]-r[a]
        K = [zero for _ in range(d+1)]
        for c in range(a,b+1):
            K[r[c]-r[a]] += (-1)**d * mu[a][c]*Z[c][b]
        assert sum(K, zero) == zero
        bar = zero
        for k in range(d):
            bar -= K[k]
            for t in range(6-k):
                H[b][t+k] += H[a][t]*bar

h = H[-1]
assert h == h[::-1] and h[0] == mu[0][-1]
A, B, C = h[0], h[1]-5*h[0], h[2]-3*h[1]+5*h[0]
D = B**2-4*A*C
print("G coefficients, by powers of q:")
for name, f in zip("ABC", (A,B,C)):
    print(name, [(i,sp.factor(v)) for (i,),v in sp.Poly(f.as_expr(),Q).terms()])

def at(f, a, b):
    return sum(int(v)*a**i*b**j for (i,j),v in f.items())

for a,b in [(2,2),(2,3),(3,2),(2,64),(64,2)]:
    print("q,s =", (a,b), "H* ascending =", [at(f,a,b) for f in h],
          "Delta =", at(D,a,b))

# Strip a positive monomial and test polynomial positivity on the entire
# admissible quadrant, not just on a finite grid of prime powers.
u = min(i for i,j in D)
v = min(j for i,j in D)
content = abs(int(sp.gcd_list([int(c) for c in D.values()])))
P = sp.Poly.from_dict({(i-u,j-v): int(c)//content for (i,j),c in D.items()},
                      (Q,S)).as_expr()
print("Delta = content*q^u*s^v*P:", (content,u,v))
for label, qsub, ssub in [
    ("whole quadrant", Q+2, S+2),
    ("q >= s >= 2", Q+S+2, S+2),
    ("s >= q >= 2", Q+2, Q+S+2),
]:
    p = sp.Poly(P.subs({Q:qsub,S:ssub}, simultaneous=True), Q,S)
    coeffs = p.coeffs()
    print(label, "bidegree", p.degree_list(), "nonzero coefficients", len(coeffs),
          "negative coefficients", sum(1 for c in coeffs if c < 0),
          "minimum nonzero coefficient", min(coeffs), "constant", p.TC())
    if label == "whole quadrant" and min(coeffs) > 0:
        break
else:
    for a in (2,3,4,5,7,8,9,16,31,64,127,256,1024):
        p = sp.Poly(P.subs(Q,a),S)
        print("q =", a, "P(2) =", p.eval(2), "isolated roots for s >= 2:",
              p.intervals(inf=2, eps=sp.Rational(1,1000)))
```
