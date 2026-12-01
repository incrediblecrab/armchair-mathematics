import json
from functools import lru_cache
from sympy import Poly, Rational, ZZ, symbols

q, p = symbols("q p")  # Keep m = p*q layers, with 2 <= m <= q.


@lru_cache(None)
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


def flag_count(mask):
    ranks = [i for i in range(1, 5) if mask & (1 << (i - 1))]
    if not ranks:
        return 1
    d = ranks[0] - 1

    # A transverse affine d-flat is spanned by its intersections with
    # two retained layers. The only lost flats lie in omitted layers.
    # Subtract (q-m)*q^(3-d)*[3 choose d]_q from the ambient count.
    count = q**(4 - d) * (gaussian(4, d) - (1 - p) * gaussian(3, d))

    # Every ambient affine superflat of a surviving flat also survives.
    for i, j in zip(ranks, ranks[1:]):
        count *= gaussian(5 - i, j - i)
    return count


# Boolean Mobius inversion turns the flag f-vector into the flag h-vector.
h = [flag_count(mask) for mask in range(16)]
for bit in (1, 2, 4, 8):
    for mask in range(16):
        if mask & bit:
            h[mask] -= h[mask ^ bit]

# Theorem 4.9: omit a stable subset of {1,2,3} from {1,2,3,4}.
A, B, C = [
    Poly(expr, q, p, domain=ZZ)
    for expr in (h[15], h[14] + h[13] + h[11], h[10])
]
D = B*B - 4*A*C

# Every monomial of R has q-degree <= 17 and |p| <= 1.
# Hence D >= q^17*(q-K) simultaneously for every admissible density.
R = D - Poly((1 + 4*p**2) * q**18, q, p, domain=ZZ)
assert R.degree(q) <= 17
K = sum(abs(int(c)) for c in R.coeffs())

Q = 2**64
assert Q > K


def at_half_density(poly):
    v = poly.as_expr().subs({q: Q, p: Rational(1, 2)})
    assert v.is_integer
    return int(v)


a, b, c, delta = map(at_half_density, (A, B, C, D))
assert min(a, b, c) > 0 and delta == b*b - 4*a*c
print(json.dumps({
    "violates": delta < 0,
    "parameters": "rank=5, q=2^64, retained layers=q/2",
    "value": f"A={a}; B={b}; C={c}; B^2-4AC={delta}; uniform bound K={K}",
    "construction": (
        "Over F=GF(2^64), take the column matroid of all vectors "
        "(1,t,u,v,w)^T with u,v,w in F and t in F satisfying "
        "sum(t^(2^i) for i=0,...,63)=0 (absolute trace zero)."
    )
}))
