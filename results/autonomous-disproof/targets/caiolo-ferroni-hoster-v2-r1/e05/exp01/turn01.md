```python
from functools import cache
from math import prod
import sympy as sp

q, x, p = sp.symbols("q x p")
N = sp.symbols("N0:5")  # N[j] = total occupied j-dimensional cosets

@cache
def gb(n, k):
    if k < 0 or k > n:
        return sp.S.Zero
    if k == 0 or k == n:
        return sp.S.One
    return sp.expand(gb(n-1, k-1) + q**k * gb(n-1, k))

def bracket(k):
    return sum(x**i for i in range(k))

# Compute H* directly from the incidence-algebra definitions, retaining
# the contribution of every strict chain with prescribed ranks.
rows = [0]*5
for mask in range(16):
    ranks = [0] + [i for i in range(1, 5) if mask & (1 << (i-1))] + [5]
    gaps = [b-a for a, b in zip(ranks, ranks[1:])]

    # Expand mu as alternating strict chains. In one off-diagonal kernel
    # factor, a block of l gaps, total g, last gap h, has coefficient
    # (-1)^(g+l) x^(g-h) [h]_x. In (I-K)^(-1) sum over all block cuts.
    # An interior gap h therefore supplies either x^h or [h]_x.
    weight = (-1)**(5+len(gaps)) * bracket(gaps[-1])
    weight *= prod(bracket(h+1) for h in gaps[:-1])

    # Split the flag at its first non-infinity flat, an occupied coset
    # of dimension j. Below it lie infinity subspaces in its direction;
    # above it each containing direction gives exactly one occupied coset.
    for i in range(1, len(ranks)):
        j = ranks[i]-1
        count, ambient = 1, j
        for k in reversed(ranks[1:i]):
            count *= gb(ambient, k)
            ambient = k
        for a, b in zip(ranks[i:], ranks[i+1:]):
            count *= gb(5-a, b-a)
        rows[j] += count*weight

gamma_rows = []
for j, row in enumerate(rows):
    H = sp.Poly(row, x)
    A = H.nth(0)
    B = sp.expand(H.nth(1)-4*A)
    C = sp.expand(H.nth(2)-6*A-2*B)
    assert sp.expand(H.as_expr()-A*(1+x)**4-B*x*(1+x)**2-C*x*x) == 0
    gamma_rows.append((A, B, C))
    print("per N%d: (A,B,C) =" % j, tuple(map(sp.factor, (A, B, C))))

U = q**3*gb(4,1)
V = q**2*gb(4,2)
W = (q+q**2)*gb(4,1)
d = sp.expand(U+V-2*q**6)
expected = [(q**6,d,0), (0,q**3,q+q**2), (0,q**2,0),
            (0,q**3,q+q**2), (0,0,0)]
assert all(sp.expand(a-b) == 0 for row, ref in zip(gamma_rows, expected)
           for a, b in zip(row, ref))
bound = sp.factor(4*d*U/(q**6*W))
assert sp.cancel(bound-8-4*(q+1)/q**2) == 0
print("d =", sp.factor(d), "; strict ratio lower bound =", bound)

# Sharpness: for X=S x F_q^3, only directions inside the coordinate
# hyperplane miss cosets. Set |S|=pq symbolically before taking leading terms.
m = sp.symbols("m")
slab = [gb(4,j)*q**(4-j) - gb(3,j)*(q-m)*q**(3-j) for j in range(4)] + [1]
abc = [sum(slab[j]*gamma_rows[j][k] for j in range(5)) for k in range(3)]
polys = [sp.Poly(f.subs(m,p*q), q) for f in abc]
print("slab (degree in q, leading coefficient):", [(f.degree(), f.LC()) for f in polys])
limit = sp.factor(polys[1].LC()**2/(polys[0].LC()*polys[2].LC()))
print("limiting ratio =", limit, "; excess over 8 =", sp.factor(limit-8))
for Q in (2, 8, 32, 128):
    a,b,c = [int(f.subs({q:Q, m:Q//2})) for f in abc]
    print("half slab q =", Q, "; gamma =", (a,b,c),
          "; ratio =", sp.Rational(b*b,a*c))
```
