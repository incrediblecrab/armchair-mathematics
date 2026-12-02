import json
from functools import lru_cache

from sympy import Poly, symbols

# Shifted variables allow an exact coefficient-positivity certificate.
u, v = symbols("u v")
q, t = Poly(u + 2, u, v), Poly(v + 2, u, v)
one = q**0


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return one
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


# A rank-i flat is a retained affine (i-1)-flat. A transverse flat
# is spanned by its points in any two slices. Thus the only flats lost
# are those wholly contained in one of the q-t omitted slices.
W = {
    i: q**(5 - i) * gaussian(4, i - 1)
       - (q - t) * q**(4 - i) * gaussian(3, i - 1)
    for i in range(1, 5)
}


def flag_count(mask):
    ranks = [i for i in range(1, 5) if mask & (1 << (i - 1))]
    if not ranks:
        return one
    count = W[ranks[0]]
    for i, j in zip(ranks, ranks[1:]):
        # Every ambient superflat of a retained flat is retained.
        count *= gaussian(5 - i, j - i)
    return count


# Subset Mobius inversion takes flag f-numbers to flag h-numbers.
h = [flag_count(mask) for mask in range(16)]
for bit in (1, 2, 4, 8):
    for mask in range(16):
        if mask & bit:
            h[mask] = h[mask] - h[mask ^ bit]

# Theorem 4.9: omit a stable subset of {1,2,3} from {1,2,3,4}.
A = h[15]
b1, b2, b3 = (h[15 ^ bit] for bit in (1, 2, 4))
B = b1 + b2 + b3
C = h[0b1010]  # Omit {1,3}, leaving {2,4}.

# All b_i are nonnegative flag h-numbers of a geometric lattice.
# Hence B^2 >= (b1+b3)^2 >= 4*b1*b3. Certify b1*b3 > A*C
# identically on u,v >= 0 by its monomial coefficients.
gap = b1 * b3 - A * C
assert min(gap.coeffs()) > 0 and gap.coeff_monomial((0, 0)) > 0

p = 65537
s = p // 2
at = {u: p - 2, v: s - 2}
a, b, c = (int(f.as_expr().subs(at)) for f in (A, B, C))
D = b*b - 4*a*c

print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={p}, t={s}",
    "value": f"B^2-4AC={D}; (A,B,C)=({a},{b},{c})",
    "construction": (
        f"Column matroid over F_{p} of all vectors (1,j,y1,y2,y3), "
        f"one for each integer 0 <= j < {s} and each "
        f"(y1,y2,y3) in F_{p}^3, with entries reduced modulo {p}."
    ),
}))
