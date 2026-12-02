import json
from fractions import Fraction
from itertools import combinations
from math import prod

q = 65537  # prime
ranks = (1, 2, 3, 4)


def gaussian(n, k):
    """Number of k-dimensional subspaces of F_q^n."""
    return (prod(q**(n-i) - 1 for i in range(k)) //
            prod(q**(k-i) - 1 for i in range(k)))


def pg_flags(n, ranks_in_flag):
    count = 1
    for k in reversed(ranks_in_flag):
        count *= gaussian(n, k)
        n = k
    return count


def gamma(m):
    # Keep all five coordinate hyperplanes, plus the points with
    # v0 != 0 and v1/v0 in {1,...,m}. Normalize excluded points by v0=1.
    points = gaussian(5, 1) - (q - 1 - m) * (q - 1)**3

    # A line not contained in a coordinate hyperplane meets the five
    # hyperplanes in at least two distinct points: they have no common
    # projective point. Thus every line, hence every higher flat, is spanned.
    def flag_count(s):
        if s and s[0] == 1:
            return points * pg_flags(4, tuple(k - 1 for k in s[1:]))
        return pg_flags(5, s)

    def beta(s):
        return sum((-1)**(len(s) - j) * flag_count(u)
                   for j in range(len(s) + 1) for u in combinations(s, j))

    # Theorem 4.9: the allowed omitted ranks are the stable subsets of {1,2,3}.
    a = beta(ranks)
    b = sum(beta(tuple(k for k in ranks if k != j)) for j in (1, 2, 3))
    c = beta((2, 4))
    return a, b, c


# Flag counts are affine in m; C contains no rank-one flag and is constant.
a0, b0, c = gamma(0)
a1, b1, _ = gamma(1)
slope = Fraction(b1 - b0, a1 - a0)
intercept = b0 - slope * a0
assert slope > 0 and intercept > 0 and a0 > 0 and a1 > a0

# B = slope*A + intercept. Thus 4AC/B^2 increases up to
# A = intercept/slope and decreases thereafter. Only its two integer
# neighbors in parameter space can maximize the ratio (clamp at endpoints).
critical_m = (intercept / slope - a0) / (a1 - a0)
lo = max(0, min(q - 1, critical_m.numerator // critical_m.denominator))


def ratio(m):
    a, b, c = gamma(m)
    return Fraction(4 * a * c, b * b)


m = max((lo, min(lo + 1, q - 1)), key=ratio)
a, b, c = gamma(m)
discriminant = b*b - 4*a*c

print(json.dumps({
    "violates": discriminant < 0,
    "parameters": f"q={q}, m={m}, rank=5",
    "value": f"B^2-4AC={discriminant}; (A,B,C)=({a},{b},{c}); 4AC/B^2={ratio(m)}",
    "construction": (
        f"Over F_{q}, take one vector v=(v0,v1,v2,v3,v4) per projective "
        "point, normalized so its first nonzero coordinate is 1. Keep v if "
        f"some coordinate is zero or if v0 != 0 and v1/v0 is in {{1,...,{m}}} "
        "(field arithmetic). Independence is linear independence over this field."
    )
}))
