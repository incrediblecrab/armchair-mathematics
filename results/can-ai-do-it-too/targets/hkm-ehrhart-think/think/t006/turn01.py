import json

"""
Let A_d and C_d be the complete-graph and cross-polytope Ehrhart
polynomials in dimension d. Deleting q disjoint edges gives exactly

    H = A_d - (q/2)(C_d - C_{d-2}).

To see this from the polytope definition, take an integer vector of sum
zero. Let T be its total positive mass and L_B its l1 mass in block B.
Membership in sP requires T <= s and every L_B <= s, by convexity.
Conversely, match the T positive units to the T negative units, minimizing
within-block matches. If a match is internal to B, no match can be wholly
outside B (swap their targets). Thus exactly L_B-T matches are internal;
relay each via an outside vertex. This uses L_B edges, or T edges if no
relay was needed, proving sufficiency.

When T <= s, at most one block can violate its bound since sum L_B = 2T.
A violating pair must have opposite signs. Fix their orientation and the
outside coordinates, of l1 mass M. The pair is uniquely determined by T
and has mass 2T-M. For M < s there are ceil((s-M)/2) integers T satisfying
2T-M > s and T <= s; otherwise there are none. Hence the loss series per
pair, counting both orientations and the d-1 outside coordinates, is

    2 ((1+z)/(1-z))^(d-1) z/((1-z)^2 (1+z))
      = (HS(C_d) - HS(C_{d-2}))/2.

For the scale argument, put b_j = Gamma((j+1)/2)/(sqrt(pi)*Gamma(1+j/2)).
At the center, C_d=b_d and A_d=b_d^2 for even d; the gain per pair is
b_d/(2(d-1)). At height t, divide the paper's recurrences by b_j and
b_j^2 respectively. The lag-two coefficient is then 1, and the lag-one
coefficients are i*(2t/j+O(t/j^2)) and i*(4t/j+O(t/j^2)). Thus the
even/odd pairs accumulate phases t log d and 2t log d for t=u/log d.
Only the exact integer recurrences below are used for the certificate.
"""


def jets(d, x, cross):
    # Value and first two x-derivatives of
    # 8^j (j!)^2 i^(-j) H_j(-1/2 + i*x/16), at degrees d and d-2.
    lag2 = lag1 = (0, 0, 0)
    cur = (1, 0, 0)
    for j in range(1, d + 1):
        lag2, lag1 = lag1, cur
        if cross:  # Example 3.3
            a, b = j, 64 * j * (j - 1)**3
        else:      # Example 3.5
            a, b = 2*j - 1, 64 * (j - 1)**4

        # Scaled recurrence: P_j = a*x*P_{j-1} - b*P_{j-2}.
        v, p, h = lag1
        cur = (
            a*x*v - b*lag2[0],
            a*(v + x*p) - b*lag2[1],
            a*(2*p + x*h) - b*lag2[2],
        )
    return cur, lag2


def main():
    m = 32
    d, q = 4*m*m, 5*m
    x = 5
    a, _ = jets(d, x, cross=False)
    c, c2 = jets(d, x, cross=True)

    # Convert the degree-(d-2) jet to the degree-d scale.
    # The i^(-2) sign turns C_d - C_{d-2} into a sum here.
    scale = 64 * (d * (d - 1))**2
    v, p, h = (
        2*aj - q*(cj + scale*ck)
        for aj, cj, ck in zip(a, c, c2)
    )

    # For real-rooted F and F(x) != 0, this ratio is sum_r 1/(x-r)^2.
    # Its floor has negative sign exactly when the ratio does.
    assert v != 0
    score = (p*p - v*h) // (v*v)
    print(json.dumps({
        "violates": score < 0,
        "parameters": f"m={m}, d={d}, missing pairs={q}, imaginary height=5/16",
        "value": f"floor((F'(5)^2-F(5)*F''(5))/F(5)^2) = {score}; "
                 "F(x)=H(-1/2+i*x/16)",
        "construction": f"Vertices 0 through {d}. Include every unordered "
                        f"edge except {{2j,2j+1}} for 0 <= j < {q}. "
                        "For the predecessor in (ii), delete vertex 0."
    }))


if __name__ == "__main__":
    main()
