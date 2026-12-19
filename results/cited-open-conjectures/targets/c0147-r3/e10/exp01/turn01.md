```python
from itertools import combinations, product
from functools import cache
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

# Universal cancellation, with V_i=q^(lambda_i+4-i) (one-based i)
# and B=q^(b+2). Use each complementary pair exactly once.
V = sp.symbols("V0:4")
B = sp.Symbol("B")
paired = 0
for j in (1, 2, 3):
    k, l = sorted(set(range(4)) - {0, j})
    paired += ((-1)**(j-1) * (V[j]-V[0]) * (V[l]-V[k])
               * (B-V[0]*V[j]) * (B-V[k]*V[l]))
print("generic three-pair residual:", sp.expand(paired))
assert sp.expand(paired) == 0

# Universal projection kernel. X=q^(m+1), Z=z^(m+1);
# U=sum_{j=0}^m [j+1][m-j+1] z^j.
q, z, X, Z = sp.symbols("q z X Z")
U = ((1+q*X)*(1-Z)/(1-z) - q*(1-X*Z)/(1-q*z)
     - X*(1-Z/X)/(1-z/q))/(1-q)**2
G = (1-z)*(1-q*z)*(1-z/q)
rhs = ((1-X)*(1-z*z*Z) - (1-q*q*X)*(z-z*Z)/q)/(1-q)
residual = sp.cancel(G*U-rhs)
print("generic projection-kernel residual:", residual)
assert residual == 0

# Independent checkpoint calculation: enumerate Schur tableaux by
# interlacing shapes, then triangularly expand in two-variable P's.
# Neither the alternant nor the proposed product is used in this extraction.
R, Q = ring("Q", sp.ZZ)

@cache
def br(j):
    assert j >= 1
    return sum((Q**e for e in range(j)), R.zero)

def down(shape):
    return product(*(range(v, u+1) for u, v in zip(shape, shape[1:])))

def projected(shape, b):
    n = sum(shape)
    counts = [Counter() for _ in range(b+1)]
    for t in down(shape):
        for v in down(t):
            e = n-sum(v)
            if e <= b:
                for d in range(v[1], v[0]+1):
                    counts[e][sum(v)-d+n-sum(t)] += 1
    c = [sum((mult*Q**exp for exp, mult in row.items()), R.zero)
         for row in counts]
    for i in range(b):
        m = n-2*i
        for j in range(i+1, b+1):
            c[j] = br(m+1)*c[j] - c[i]*br(j-i+1)*br(m-j+i+1)
    return c[b]  # same denominator-clearing factor for every shape of size n

def check(lam, a, b):
    r, s, h, w = lam
    assert sum(lam) == a+b and a > b > s+w
    E = min(r+w+2, s+h+2)
    removed = br(a-b+1)*br(b+1)*br(a+3)
    actual = (removed*projected(lam, b)).exquo(projected((a,b,0,0), b))
    factors = (r-w+3, s-h+1, E-b-1, a-E+3)
    expected = R.zero
    if b <= E-2:
        expected = Q**(h+w)
        for f in factors:
            expected *= br(f)
    assert actual == expected, (lam, a, b, actual, expected)
    M = R.one
    for i, length in enumerate((a,b), 1):
        for j in range(1, length+1):
            if (i,j) not in ((1,b+1),(2,1),(1,1)):
                M *= br(length-j+2*(1+int(i == 1 and j <= b)))
    coeffs = {e: int(c) for (e,), c in (M*actual).items()}
    if not coeffs:
        print(lam, (a,b), "E =", E, "C = 0")
    else:
        lo, hi = min(coeffs), max(coeffs)
        assert all(coeffs.get(e,0) > 0 for e in range(lo,hi+1))
        print(lam, (a,b), "E =", E, "C/M shift and brackets =", h+w, factors,
              "full support =", (lo,hi), "endpoint coefficients =",
              (coeffs[lo],coeffs[hi]), "next coefficient =", coeffs.get(lo+1,0))

check((15,9,6,3), 18, 15)
check((15,9,6,3), 17, 16)
check((8,7,5,1), 12, 9)   # opposite choice of the minimum E
check((8,7,5,1), 11, 10)
check((8,6,3,1), 10, 8)   # coincident complementary exponents
```
