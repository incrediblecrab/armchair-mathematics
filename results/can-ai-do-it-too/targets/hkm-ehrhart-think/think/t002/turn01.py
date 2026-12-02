import json
from math import factorial

"""
Derivation of the matching correction from the lattice-point definition.

For an integer vector of coordinate sum zero, let m be its positive mass
and b_i the sum of absolute coordinates in part i. Membership in kP
requires m <= k and every b_i <= k, by the inequalities on edge vectors.
These conditions suffice: match positive units to negative units outside
their part. The maximum Hall deficiency is max(0, max_i(b_i-m)), since
a set meeting two parts sees every negative unit. Pair remaining units
by paths of length at most two. This uses at most m + deficiency edges.

The complete graph requires only m <= k. Among its points at most one
part can violate b_i <= k, since sum(b_i) = 2m <= 2k. For a violating
pair its coordinates must have opposite signs. Fix their orientation
and all other coordinates, of total absolute mass L. If the others have
positive and negative masses P,N, the pair has magnitudes m-P,m-N.
Thus violation occurs exactly for (k+L)/2 < m <= k, giving ceil((k-L)/2)
choices when L < k and none otherwise. Summing over the other d-1
coordinates and both orientations, the loss series per deleted edge is

  2 ((1+t)/(1-t))^(d-1) sum_{h>=1} ceil(h/2) t^h
    = 2t (1+t)^(d-2)/(1-t)^(d+1).

By Example 3.3 this is half the series for C_d - C_{d-2}.

To choose the evaluation points (not to certify them), the dimension
generating functions for A_d and C_d are respectively
  2F1(1/2,-s;1;-4x/(1-x)^2)/(1-x) and (1+x)^s/(1-x)^(s+1).
For -1/2 < Re(s) < 0 their dominant singular terms at x=1 give
  A_d ~ d^(2s)/Gamma(1+s)^2,
  C_d - C_{d-2} ~ (2s/d)(2d)^s/Gamma(1+s).
With r=d/2, cancellation therefore targets
  s Gamma(1+s) (2/d)^s / 2 near 1.
The point v targets this cancellation; u has the same imaginary part.
"""

Q = 32


def scaled_pair(d, w, complete):
    """Values at indices d and d-2, for 2s+1 = (w+17i)/Q."""
    assert d >= 2
    # Scale the paper's Example 3.5 recurrence by Q^j (j!)^2
    # for A_j, or its Example 3.3 recurrence by Q^j j! for C_j.
    x0, y0 = 1, 0
    x1, y1 = w, 17
    for j in range(2, d + 1):
        lin = 2*j - 1 if complete else 1
        back = Q**2 * (j-1)**(4 if complete else 2)
        x = lin * (w*x1 - 17*y1) + back*x0
        y = lin * (17*x1 + w*y1) + back*y0
        if j == d:
            return (x, y), (x0, y0)
        x0, y0, x1, y1 = x1, y1, x, y


def squared_norm(d, r, a):
    """Squared Gaussian-integer norm of 2 Q^d (d!)^2 H((a+17i)/64)."""
    w = Q + a
    A, _ = scaled_pair(d, w, True)
    C, Cprev = scaled_pair(d, w, False)
    align = Q**2 * d * (d-1)
    factor = r * factorial(d)
    return sum((2*x - factor*(y - align*z))**2
               for x, y, z in zip(A, C, Cprev))


r = 2048
d = 2*r
inner = squared_norm(d, r, -20)
outer = squared_norm(d, r, -14)
assert inner > 0
print(json.dumps({
    "violates": outer < inner,
    "parameters": f"d={d}, r={r}, u=(-20+17i)/64, v=(-14+17i)/64",
    "value": f"floor(4*|H(v)|^2/|H(u)|^2) = {4*outer // inner}",
    "construction": (
        f"On vertices 1 through {d+1}, join every distinct pair except "
        f"{{2j-1,2j}} for 1 <= j <= {r}. Take the convex hull of both "
        f"oriented edge differences for every edge in the lattice Z^{d+1}."
    )
}))
