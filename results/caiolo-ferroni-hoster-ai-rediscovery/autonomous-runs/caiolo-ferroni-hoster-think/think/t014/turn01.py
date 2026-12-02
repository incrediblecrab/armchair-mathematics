import json
from functools import lru_cache

import sympy as sp

q, t = sp.symbols("q t")


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return sp.Integer(1)
    return sp.expand(gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k))


# Retain a union of hyperplanes containing all five coordinate hyperplanes.
# Every projective line is spanned: if not contained in one of those five,
# it meets them in at least two points, since they have no common point.
# Thus every subspace of vector dimension >= 2 still represents a flat.
# Write the number of retained points as [4 choose 1]_q + t.
Z = sp.eye(6)
for i in range(5):
    for j in range(i + 1, 6):
        Z[i, j] = gaussian(5 - i, j - i)
Z[0, 1] = gaussian(4, 1) + t

# Z[i,j] counts rank-j superflats of any fixed rank-i flat. On functions
# constant by rank, incidence convolution acts by matrix multiplication.
mu = Z.inv()


def dual_chow_at(x):
    x = sp.Integer(x)
    h = [0] * 5 + [1]
    for i in range(4, -1, -1):
        total = 0
        for j in range(i + 1, 6):
            # chi^rev = mu^rev * zeta; sign twist uses the whole interval.
            rev_chi = sum(x**(k - i) * mu[i, k] * Z[k, j]
                          for k in range(i, j + 1))
            total += (-1)**(j - i) * rev_chi * h[j]
        # Last column of -inverse(reduced kernel), whose diagonal is -1.
        h[i] = sp.expand(total / (x - 1))
    return h[0]


# H(x) = A(1+x)^4 + B*x*(1+x)^2 + C*x^2.
A = dual_chow_at(0)
C = dual_chow_at(-1)
B = sp.expand((A + 4*C - dual_chow_at(-2)) / 2)

# Exact family-wide certificate:
# D = (b*t - d)^2 + 4*t*(b*d - a*C), with t > 0.
a, b, d = A.coeff(t), B.coeff(t), B.subs(t, 0)
assert sp.expand(A - a*t) == sp.expand(B - b*t - d) == 0
assert not C.has(t)
margin = sp.Poly(b*d - a*C, q)
assert not margin.is_zero and all(v >= 0 for v in margin.all_coeffs())

Q = 65537  # prime
m = (Q - 1) // 2
# The hyperplane x0=0 contributes [4 choose 1]_Q points. In the
# complementary chart x0=1, exactly (Q-m)*(Q-1)^3 points are excluded.
T = Q**4 - (Q - m)*(Q - 1)**3
assert T > 0
av, bv, cv = (int(f.subs({q: Q, t: T})) for f in (A, B, C))
disc = bv*bv - 4*av*cv

print(json.dumps({
    "violates": disc < 0,
    "parameters": f"rank=5, q={Q}, m={m}",
    "value": f"gamma=[{av},{bv},{cv}]; B^2-4AC={disc}",
    "construction": (
        f"Over F_{Q}, take one vector per projective point [x0:x1:x2:x3:x4] "
        f"satisfying x0=0, or x2*x3*x4=0, or x1=a*x0 for some integer "
        f"0<=a<{m}. Independence is linear independence over F_{Q}."
    )
}))
