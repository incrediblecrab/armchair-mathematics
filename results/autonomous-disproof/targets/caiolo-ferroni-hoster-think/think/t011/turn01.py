import json
from functools import lru_cache
from itertools import combinations

from sympy import Poly, Rational, oo, symbols

q, p = symbols("q p")
half = Rational(1, 2)


@lru_cache(None)
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


@lru_cache(None)
def flags(ranks):
    if not ranks:
        return 1

    # A rank-j flat spans an affine d-space, d=j-1. Every transverse
    # d-space is spanned: it meets at least two retained layers in parallel
    # (d-1)-spaces. A horizontal d-space survives exactly in a retained layer.
    d = ranks[0] - 1
    horizontal = gaussian(3, d)
    count = q**(4 - d) * (gaussian(4, d) - horizontal + p * horizontal)

    # Every ambient superflat of a surviving flat is itself spanned.
    # Its direction is chosen in the quotient by the current direction.
    for i, j in zip(ranks, ranks[1:]):
        count *= gaussian(5 - i, j - i)
    return count


def beta(ranks):
    return sum(
        (-1)**(len(ranks) - k) * flags(s)
        for k in range(len(ranks) + 1)
        for s in combinations(ranks, k)
    )


# Theorem 4.9: omit a stable subset of {1,2,3} from the descent ranks.
full = (1, 2, 3, 4)
A = beta(full)
B = sum(beta(tuple(j for j in full if j != i)) for i in (1, 2, 3))
C = beta((2, 4))
delta = (B**2 - 4*A*C).expand()

# Each flag count is affine in p, so delta is quadratic in p.
# In the basis (1-p)^2, 2p(1-p), p^2, positive coefficients certify
# positivity throughout [0,1]. Use exact Sturm counts for their signs.
d0, dh, d1 = (delta.subs(p, t) for t in (0, half, 1))
for coeff in (d0, 2*dh - (d0 + d1)/2, d1):
    f = Poly(coeff, q, domain="QQ")
    assert f.eval(8) > 0 and f.count_roots(8, oo) == 0
for layers in (2, 3, 4):
    assert delta.subs({q: 4, p: Rational(layers, 4)}) > 0

size = 2**20
instance = {q: size, p: half}
a, b, c = (int(f.subs(instance)) for f in (A, B, C))
value = b*b - 4*a*c
print(json.dumps({
    "violates": value < 0,
    "parameters": f"rank=5, q=2^20={size}, retained layers={size//2}",
    "value": f"B^2-4AC={value}; A={a}; B={b}; C={c}",
    "construction": (
        "Over F=GF(2^20), take the column matroid of all vectors "
        "(1,z1,z2,z3,z4) with zi in F and absolute trace "
        "sum(z1^(2^i) for i=0,...,19)=0. Independence is over F."
    )
}))
