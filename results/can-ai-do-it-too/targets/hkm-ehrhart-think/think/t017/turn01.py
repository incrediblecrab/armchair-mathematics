import json
from math import gcd


def main():
    """
    Let A_d and C_d denote the complete-graph and cross-polytope
    Ehrhart polynomials in dimension d, respectively.

    For a sum-zero lattice vector let T be its positive mass and B_i
    its absolute mass in part i. The minimum edge transport cost is
    max(T, max_i B_i). Indeed these are lower bounds even for fractional
    transport. Matching positive to negative units across parts has Hall
    deficiency max(0, max_i B_i - T): units from two distinct parts
    together see all negative units. Unmatched pairs cost at most two
    edges each. Thus the cost tests membership in mP itself.

    Under T <= m, at most one part has B_i > m. For an offending
    doubleton choose its sign orientation, the other coordinates y,
    and b = m-T >= 0. Its two entries are then forced by T, and it
    offends exactly when m >= ||y||_1 + 2b + 1. Summing t^m over
    these choices gives 2t(1+t)^(d-2)/(1-t)^(d+1) per doubleton.
    By the cross-polytope series this counts (C_d-C_{d-2})/2.
    Hence H = A_d - r*(C_d-C_{d-2})/2.

    For the growth rates, the C recurrence gives its series in d as
    exp(s*U)/(1-z), U=log((1+z)/(1-z)). Thus the j-th derivative of
    C_d-C_{d-2} at zero is [z^d](1+z)U^j. For odd d, U'=2/(1-z^2)
    and the odd harmonic sum give, for j=1,2,3 respectively,
    2/d, (4 log d + O(1))/d, (6 log^2 d + O(log d))/d.
    The A recurrence gives A_d'(0)=2*sum_{i=1}^d 1/i. Its known
    on-line roots bound its second and third log derivatives by
    O(A_d'(0)), since |1/rho|^2=2 Re(-1/rho) and |1/rho|<=2.
    Expanding log H through order three gives the rates in the text.
    """
    n = 10000
    r, d = n // 2, n - 1

    # After s=M*x every binom(s,j), j<=d, has integer coefficients:
    # it is (M*x/j) times the product of (M*x/i-1) for 1<=i<j.
    # This clears denominators for all the integer-valued polynomials.
    M = 1
    for i in range(2, d + 1):
        M *= i // gcd(M, i)
    shift = 2 * M

    def step(older, prev, a, b, den):
        # Taylor jet of (a*(1+2*M*x)*prev + b*older)/den.
        out = []
        for j in range(4):
            t = prev[j] + (shift * prev[j - 1] if j else 0)
            q, rem = divmod(a * t + b * older[j], den)
            assert rem == 0
            out.append(q)
        return tuple(out)

    a0, a1 = (1, 0, 0, 0), (1, shift, 0, 0)
    c0, c1 = a0, a1
    for k in range(2, d + 1):
        # Examples 3.5 and 3.3, retaining terms through x^3.
        a0, a1 = a1, step(a0, a1, 2*k - 1, (k - 1)**2, k*k)
        cm2, c0, c1 = c0, c1, step(c0, c1, 1, k - 1, k)

    h0, h1, h2, h3 = (
        a - r * (c - old) // 2 for a, c, old in zip(a1, c1, cm2)
    )
    assert h0 == 1 and h1 > 0
    # h_j = [x^j]H(M*x). Integer floor preserves the test against -9.
    value = (12*h3 - 12*h1*h2 + 4*h1**3) // (M*M*h1)
    print(json.dumps({
        "violates": value < -9,
        "parameters": f"vertices={n}, doubletons={r}, dimension={d}",
        "value": f"floor(2*(log H)'''(0)/(log H)'(0)) = {value}",
        "construction": (
            f"On vertices 0,...,{n-1}, join u<v exactly when u//2 != v//2. "
            "Take the convex hull of both signs of e_u-e_v for every edge "
            "in the standard integer lattice. For (ii), delete vertex 0."
        )
    }))


if __name__ == "__main__":
    main()
