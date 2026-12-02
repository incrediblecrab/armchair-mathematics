```python
from itertools import combinations
from functools import cache
from math import prod
import sympy as sp

s = sp.Symbol("s")
S = sp.Poly(s, s, domain=sp.QQ)
Q = S**2
one = S**0
zero = 0*one
half = sp.Rational(1, 2)

@cache
def gb(n, k, e):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gb(n-1, k-1, e) + S**(e*k)*gb(n-1, k, e)

def flags(T, p):
    # p = dim over F_s of ker(ell) intersect F_s^4.
    total = zero
    for j in range(len(T)+1):
        I, aff = T[:j], T[j:]
        k = I[-1] if I else 0
        below = prod((gb(b, a, 1) for a,b in zip(I, I[1:])), start=one)
        W = gb(4, k, 1)
        if not aff:
            total += below*W
            continue
        dims = [r-1 for r in aff]
        d = dims[0]
        above = prod((gb(4-a, b-a, 2) for a,b in zip(dims, dims[1:])), start=one)
        # W is the largest rational infinity space and D the smallest affine
        # direction. Every coset of D meets the slab unless D <= ker(ell),
        # in which case exactly half do. A nonempty section spans its coset:
        # its size is >= q^d/2 > q^(d-1) for d>0.
        all_pairs = W*gb(4-k, d-k, 2)
        kernel_pairs = gb(p, k, 1)*gb(3-k, d-k, 2)
        total += below*above*Q**(4-d)*(all_pairs - kernel_pairs.mul_ground(half))
    return total

def kernel_weight(T, x):
    # Put Z=(zeta^rev)^sgn and J=zeta^sgn. The twisted kernel is Z^-1 J,
    # hence H*=((xZ-J)/(x-1))^-1 Z. Expand the unitriangular inverse by
    # chains; combine the two terms according as the final Z-step is strict
    # or diagonal. This uses integer geometric sums even at x=1.
    ranks = (0,) + T + (5,)
    gaps = [b-a for a,b in zip(ranks, ranks[1:])]
    geo = lambda n: sum(x**i for i in range(n))
    return (-1)**(5+len(gaps))*prod(geo(d+1) for d in gaps[:-1])*geo(gaps[-1])

subsets = [T for j in range(5) for T in combinations(range(1,5), j)]
G = {}
for p, name, checkpoint in [
    (3, "x1", (273408,580000,95708)),
    (2, "x1+alpha*x2", (281344,583412,95720)),
]:
    f = {T: flags(T, p) for T in subsets}
    H = lambda x: sum((n*kernel_weight(T,x) for T,n in f.items()), start=zero)
    A, C = H(0), H(-1)
    B = (H(1)-16*A-C).mul_ground(sp.Rational(1,4))
    G[p] = A,B,C
    assert tuple(g.eval(2) for g in G[p]) == checkpoint
    for x in (2,3):
        assert H(x) == (1+x)**4*A + x*(1+x)**2*B + x*x*C
    print(name, "s=4 gamma:", tuple(g.eval(4) for g in G[p]))
    print("s=4 discriminant:", (B**2-4*A*C).eval(4))
    print("limit 4AC/B^2:", sp.limit((4*A*C).as_expr()/(B**2).as_expr(), s, sp.oo))
    for label, g in [("A",A), ("B",B), ("C",C), ("B^2-4AC",B**2-4*A*C),
                     ("B^2-8AC",B**2-8*A*C), ("B^2-12AC",B**2-12*A*C)]:
        shifted = g.shift(2)
        co = shifted.all_coeffs()
        print(label, "degree", g.degree(), "min shifted coeff", min(co),
              "constant", shifted.nth(0), "negative coeffs", sum(int(z<0) for z in map(float,co)))
    print("2*gamma in s (descending coefficient lists):",
          [[int(z) for z in (2*g).all_coeffs()] for g in G[p]])
print("mixed minus aligned gamma:",
      [sp.factor((g-h).as_expr()) for g,h in zip(G[2],G[3])])
```
