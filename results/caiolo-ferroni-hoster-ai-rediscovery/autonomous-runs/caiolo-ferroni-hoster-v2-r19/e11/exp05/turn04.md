```python
from itertools import combinations
from fractions import Fraction
import sympy as sp

q, t = sp.symbols("q t")
s = (q+1)*(q**2+1)                 # line directions in affine four-space
h = q**2+q+1
p = (q**2+1)*h                     # plane directions
iso = (q+1)**2                     # rank-one matrix directions
D = q*(q**2-1)/2                   # directions of each nonzero determinant character

def determinant_flags(include_zero, exceptional=False):
    # q >= 7, or q = 5 with exceptional=True.
    n = D*(q-1) + include_zero*(q**3+q**2-q)
    # Along each isotropic direction r, constant traces are indexed by
    # r^perp/r, a split binary form. All remaining traces are nonconstant linear.
    empty = iso*((q-1)**2/2 + (1-include_zero)*(2*q-1))
    # A nonisotropic direction has q^2 cosets of centered value zero.
    empty += (1-include_zero)*D*q**2
    singleton = include_zero*D*q**2
    if exceptional and not include_zero:
        # Nonzero centered value, square direction, two isotropic points.
        singleton += D*(q-1)/2*(q**2+q)
    L = q**3*s-empty-singleton
    I = n*s-singleton

    # A rank-one plane direction has radical r and is determined by
    # a nonisotropic direction in the split binary space r^perp/r.
    weak = iso*(q-1)/2
    empty_planes = (1-include_zero)*(2*(q+1)+weak)
    line_planes = include_zero*weak
    if exceptional and not include_zero:
        line_planes += (q-1)*weak
    f = {(): 1, (1,): n, (2,): L, (1,2): I,
         (3,): q**2*p-empty_planes-line_planes,
         (1,3): n*p-q*line_planes, (2,3): L*h-line_planes,
         (1,2,3): I*h-q*line_planes}
    for T, v in list(f.items()):
        f[T+(4,)] = v*(q*s, s, h, q+1)[T[-1] if T else 0]
    return f, (empty, singleton, empty_planes, line_planes)

def gamma(f):
    def evalH(x):
        Q = [(-1)**j*sum(x**i for i in range(j+1)) for j in range(6)]
        ans = 0
        for T, v in f.items():
            ranks = (0,)+T
            g = 5-ranks[-1]
            ans += v*sp.prod(-Q[b-a] for a,b in zip(ranks,ranks[1:]))*((-x)**g-Q[g])
        return sp.expand(ans)
    A,C,h1 = [evalH(x) for x in (0,-1,1)]
    return A, sp.expand((h1-16*A-C)/4), C

for z in (0,1):
    f5, profile = determinant_flags(z, True)
    actual = tuple(int(v.subs(q,5)) for v in gamma(f5))
    assert actual == [(1676051,3013777,412861), (3714096,4671037,530581)][z]
    print("q=5 include_zero", z, "empty lines, singleton lines, empty planes, line planes:",
          tuple(int(v.subs(q,5)) for v in profile))
    f, profile = determinant_flags(z)
    A,B,C = gamma(f)
    print("q>=7 include_zero", z)
    for name,v in zip("ABC",(A,B,C)):
        print(name, "=", sp.factor(v))
    lin = sp.factor(2*(q*B-2*A-q**2*C))
    co = sp.Poly(lin.subs(q,t+7),t).all_coeffs()[::-1]
    print("2(qB-2A-q^2 C) at q=t+7, ascending coefficients:", co)
    if not all(c > 0 for c in co):
        co = sp.Poly((B**2-8*A*C).subs(q,t+7),t).all_coeffs()[::-1]
        print("direct margin coefficients:",co)
    J = sp.cancel(4*A*C/B**2)
    print("J at infinity:", sp.series(J,q,sp.oo,3))
    for v in (7,11,13):
        a,b,c = (int(F.subs(q,v)) for F in (A,B,C))
        print(v, "flats", [int(f[(k,)].subs(q,v)) for k in range(1,5)],
              "gamma", (a,b,c), "discriminant", b*b-4*a*c,
              "J", Fraction(4*a*c,b*b))
```
