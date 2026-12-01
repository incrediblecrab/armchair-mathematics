```python
import sympy as sp
from functools import cache
from itertools import combinations, pairwise
from math import prod

q, m, x, t, h, delta = sp.symbols("q m x t h delta")

@cache
def G(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return sp.expand(G(n-1, k-1) + q**k * G(n-1, k))

# A rank-(d+1) flat is the trace of a spanned affine d-space.
# Count transverse spaces, then spaces contained in a selected slice.
N = {d+1: q**(2*(4-d))*G(3, d-1) + m*q**(3-d)*G(3, d)
     for d in range(4)}
N[5] = 1

# From Definitions 2.4, 2.8 and 3.1 the dual kernel is R^{-1}S,
# with R_j=(-x)^j and S_j=(-1)^j. Thus Q H*=R, Q=(xR-S)/(x-1).
def Q(j):
    return (-1)**j * sum(x**i for i in range(j+1))

# Above every nonempty flat all affine superspaces survive. Their
# directions modulo the direction of the flat form a subspace lattice.
upper = [sp.Integer(1)]
for d in range(1, 5):
    upper.append(sp.expand((-x)**d - sum(
        G(d, k)*Q(k)*upper[d-k] for k in range(1, d+1))))
H = sp.expand((-x)**5 - sum(N[k]*Q(k)*upper[5-k] for k in range(1, 6)))
A = sp.factor(H.coeff(x, 0))
B = sp.expand(H.coeff(x, 1) - 4*A)
C = sp.expand(H.coeff(x, 2) - 6*A - 2*B)
assert sp.expand(H - A*(1+x)**4 - B*x*(1+x)**2 - C*x**2) == 0

# Independent calculation via flags and Theorem 4.9.
def flag(D):
    return N[D[0]] * prod(G(5-i, j-i) for i, j in pairwise(D)) if D else 1

def beta(D):
    return sum((-1)**(len(D)-k)*flag(T)
               for k in range(len(D)+1) for T in combinations(D, k))

by_flags = (beta((1,2,3,4)),
            beta((2,3,4)) + beta((1,3,4)) + beta((1,2,4)),
            beta((2,4)))
assert all(sp.expand(a-b) == 0 for a,b in zip((A,B,C), by_flags))

print("A =", A)
for name, f in (("B", B), ("C", C)):
    print(name, "constant and slope in m:", f.coeff(m,0), ";", f.coeff(m,1))

# L>0 implies B>2A/q+qC >= sqrt(8AC).
L = q*B - 2*A - q**2*C
shift = sp.Poly(L.subs({q:2+t, m:2+h}), h, t)
assert shift.degree(h) == 1
for i in (0, 1):
    row = [shift.coeff_monomial(h**i*t**j) for j in range(shift.degree(t)+1)]
    print("L(2+t,2+h), coefficient of h^%d in ascending t:" % i, row)
    assert all(c > 0 for c in row)

for Q0, M0 in ((2,2), (3,2), (4,2), (5,5)):
    a,b,c = (f.subs({q:Q0, m:M0}) for f in (A,B,C))
    print((Q0,M0), "(A,B,C) =", (a,b,c), "B²-8AC =", b*b-8*a*c,
          "J =", 4*a*c/b**2)

for name, replacement in (("fixed m", m), ("m=delta*q", delta*q)):
    print(name, "leading (q-degree, coefficient) for A,B,C:",
          [(p.degree(), p.LC()) for p in
           (sp.Poly(f.subs(m,replacement),q) for f in (A,B,C))])
```
