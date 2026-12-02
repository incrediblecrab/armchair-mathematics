import json
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate

q = 65537  # prime


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


def dual_row(d, points, upper):
    """H*(bottom, top); every positive-rank flat has a full subspace upper interval."""
    mu = [1]  # mu[j] is the sum of bottom-to-flat Mobius values at rank j
    h = [0] * d
    for k in range(1, d + 1):
        # Sum chi^rev(bottom,F) over rank-k flats F. Its x^j coefficient
        # counts each rank-j Mobius value once for every F containing it.
        coeff = [points if k == 1 else gaussian(d, k)]
        coeff.extend(mu[j] * gaussian(d - j, k - j) for j in range(1, k))
        mu.append(-sum(coeff))  # coefficient of x^k, since chi^rev(1)=0

        # Division by x-1 gives negative prefix sums. Apply the sign twist
        # and the recurrence H*(0,1) = sum_{F>0} reduced_kernel(0,F) H*(F,1).
        for i, prefix in enumerate(accumulate(coeff)):
            reduced = (-1)**(k + 1) * prefix
            for j, v in enumerate(upper[d - k]):
                h[i + j] += reduced * v
    return h


upper = [[1]]
for d in range(1, 5):
    upper.append(dual_row(d, gaussian(d, 1), upper))

s = gaussian(4, 1)  # points at infinity
u_min = q**4 - (q - 1)**4  # affine points with a zero coordinate
u_max = q**4


def gamma(u):
    h = dual_row(5, s + u, upper)
    a = h[0]
    b = h[1] - 4 * a
    c = h[2] - 6 * a - 2 * b
    assert h == [a, 4*a + b, 6*a + 2*b + c, 4*a + b, a]
    return a, b, c


# The bottom row is affine in the number of points: all upper intervals
# are unchanged. Determine its affine coefficients from the two endpoints.
a0, b0, c0 = gamma(u_min)
a1, b1, c1 = gamma(u_max)
slope, rem = divmod(b1 - b0, u_max - u_min)
assert rem == 0
intercept = b0 - slope * u_min
assert (a0, a1) == (q**6 * u_min, q**6 * u_max)
assert c0 == c1 == q**2 * s**2
assert slope == q**2 * (2*q**3 + 3*q**2 + 2*q + 1)
assert intercept == q**4 * (q**5 + 2*q**4 + 3*q**3 + 4*q**2 + 2*q + 2)

# B^2 >= 4*intercept*slope*u > 4*A*C throughout the family.
assert intercept > q**6 * s and slope > q**2 * s
# The ratio is proportional to (intercept+slope*u)^2/u, whose minimum
# over positive reals is at u=intercept/slope.
floor_opt = intercept // slope
candidates = [min(u_max, max(u_min, v)) for v in (floor_opt, floor_opt + 1)]
u = min(candidates, key=lambda v: Fraction((intercept + slope*v)**2, v))

a, b, c = gamma(u)
delta = b*b - 4*a*c
print(json.dumps({
    "violates": delta < 0,
    "parameters": f"q={q}, retained affine points u={u}",
    "value": f"gamma=[{a},{b},{c}]; B^2-4AC={delta}; B^2/(4AC)={Fraction(b*b, 4*a*c)}",
    "construction": (
        f"In PG(4,{q}) retain every point at infinity (X0=0). In the affine "
        f"chart [1:x1:x2:x3:x4] retain every tuple with a zero coordinate, "
        f"then the lexicographically first {u-u_min} tuples with all coordinates "
        f"nonzero, using residues 1 through {q-1} in increasing order. "
        f"The matroid rank of a subset is its vector span dimension over F_{q}."
    ),
}))
