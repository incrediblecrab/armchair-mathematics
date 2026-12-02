import json


def main():
    """
    Write A_j for the complete-graph Ehrhart polynomial in dimension j
    and C_j for the cross-polytope polynomial (Examples 3.5 and 3.3).

    To count the effect of deleting a matching, let p be the positive
    coordinate sum of a zero-sum lattice vector. In the complete graph,
    shipping the p units from positive to negative vertices costs p edges.
    After deleting a matching, the only possible direct-shipping deficit
    is at a deleted source-sink pair: any two distinct sources together
    reach every sink. By the capacitated Hall condition, the deficit is
    max(0, max_pair(|x_i|+|x_j|-p)). Each unmatched unit costs one extra
    edge by detouring through a third vertex. This minimum shipping cost
    is the polytope gauge, since a shipment is a sum of edge vectors and
    conversely any edge flow decomposes into paths and cycles.

    Thus among vectors with p <= s, a pair excludes exactly those with
    |x_i|+|x_j| > s. Two pairs cannot both exclude a vector (total norm
    is 2p). Fix the other coordinates, of total absolute value h < s.
    For either orientation of the pair, each integer (s+h)/2 < p <= s
    determines its two coordinates uniquely. Summing over h, the lost
    Ehrhart series per pair is
        2*((1+z)/(1-z))**(d-1) * sum_{k>=1} ceil(k/2)*z**k
        = 2*z*(1+z)**(d-2)/(1-z)**(d+1).
    By the cross-polytope series, this proves the polynomial identity
        H = A_d - (r/2)*(C_d - C_{d-2}).

    The growth estimate follows from the same paper recurrences used below.
    Their two-step coefficient is ((j-1)/j)**p, with p=2 for A, p=1 for C.
    Normalize the even terms by b_{2m}=(binom(2m,m)/4**m)**p and the odd
    terms by i*b_{2m+1}, taking b_1=(2/pi)**p and the same two-step rule
    for b. Consecutive b's have ratio 1+O(1/j). At s=-1/2+it an odd/even
    step on the normalized pair is therefore a rotation by p*t/m up to
    O((abs(t)+t*t)/m**2). For t=u/log(d) the even component tends to
    cos(p*u). Finally C_{d-2}-C_d=(C_{d-2}-2it*C_{d-1})/d, giving the
    deletion scale in the paragraph. No asymptotics enter the certificate.
    """
    n = 32
    d, r = 4 * n * n, 7 * n
    X = 5  # s = -1/2 + i*X/16

    def step(v, w, k, b):
        # Value and first two derivatives of k*X*v(X) - b*w(X).
        return (k * X * v[0] - b * w[0],
                k * (v[0] + X * v[1]) - b * w[1],
                k * (2 * v[1] + X * v[2]) - b * w[2])

    # Apply the paper's recurrences after multiplying each degree-j
    # polynomial by S_j*i**(-j), S_j = 8**j * (j!)**2.
    a_prev = c_prev = (0, 0, 0)
    a = c = (1, 0, 0)
    for j in range(1, d + 1):
        m = j - 1
        a_prev, a = a, step(a, a_prev, 2*j - 1, 64*m**4)
        c_back, c_prev, c = c_prev, c, step(c, c_prev, j, 64*j*m**3)

    # F(X) = 2*S_d*i**(-d)*H(-1/2+i*X/16). The degree-(d-2)
    # term picks up a minus sign from i**(-2).
    scale = 64 * d**2 * (d - 1)**2
    v, dv, ddv = (2*h - r*(k + scale*l)
                  for h, k, l in zip(a, c, c_back))

    # For real-rooted F, (F'^2-F*F'')/F^2 is a sum of inverse squares
    # at every real nonroot. The integer floor preserves the negative test.
    assert v != 0
    q = (1024 * (dv*dv - v*ddv)) // (v*v)
    print(json.dumps({
        "violates": q < 0,
        "parameters": f"n={n}, d={d}, deleted pairs={r}, X={X}",
        "value": f"floor(1024*(F'^2-F*F'')/F^2) at X={X} is {q}",
        "construction": (
            f"On vertices 0 through {d}, take every edge except "
            f"{{2j,2j+1}} for 0 <= j < {r}. For the companion in (ii), "
            "delete vertex 0 from its size-two part."
        )
    }))


if __name__ == "__main__":
    main()
