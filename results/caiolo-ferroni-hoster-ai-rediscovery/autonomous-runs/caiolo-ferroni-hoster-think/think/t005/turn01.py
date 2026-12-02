import json
from fractions import Fraction


def gaussian(n, k, q):
    v = 1
    for j in range(1, k + 1):
        v = v * (q**(n - j + 1) - 1) // (q**j - 1)
    return v


def gamma(q, n):
    # Compress an incidence function by summing each row over endpoints
    # of rank j. For zeta these sums depend only on the starting rank i:
    # above any retained point or higher flat, the upper interval is intact.
    # Convolution of such functions is ordinary matrix multiplication.
    r = 5
    z = [[0] * (r + 1) for _ in range(r + 1)]
    mu = [row.copy() for row in z]
    for i in range(r + 1):
        mu[i][i] = 1
        for j in range(i, r + 1):
            z[i][j] = n if (i, j) == (0, 1) else gaussian(r - i, j - i, q)
            if j > i:
                mu[i][j] = -sum(mu[i][k] * z[k][j] for k in range(i, j))

    def dual_chow(x):
        h = [0] * r + [1]
        for i in reversed(range(r)):
            for j in range(i + 1, r + 1):
                # chi^rev = mu^rev * zeta; sign-twist before reducing.
                kernel = (-1)**(j - i) * sum(
                    x**(k - i) * mu[i][k] * z[k][j] for k in range(i, j + 1)
                )
                reduced, rem = divmod(kernel, x - 1)
                assert rem == 0
                h[i] += reduced * h[j]  # reduced kernel has diagonal -1
        return h[0]

    # H(x) = A(1+x)^4 + B*x*(1+x)^2 + C*x^2.
    a, c = dual_chow(0), dual_chow(-1)
    b, rem = divmod(dual_chow(2) - 81*a - 4*c, 18)
    assert rem == 0
    return a, b, c


def main():
    q = 65537
    total = gaussian(5, 1, q)
    # Keep the five coordinate hyperplanes. A line not contained in one
    # meets them in at least two distinct points: their common intersection
    # is empty in projective space. Thus every subspace of rank >= 2 is spanned.
    base = total - (q - 1)**4
    a, b, c = gamma(q, base)
    a1, b1, c1 = gamma(q, base + 1)
    da, db = a1 - a, b1 - b

    # Every flag count is constant or linear in n according as it omits
    # or includes rank 1. C = beta({2,4}) is constant. For k extra points,
    # the derivative of (b+db*k)^2/(a+da*k) has the sign of
    # 2*db*a - da*b + da*db*k, so only two adjacent integers need checking.
    assert min(a, b, c, da, db) > 0 and c1 == c
    floor_k = (da*b - 2*db*a) // (da*db)
    candidates = [min(total - base, max(0, k)) for k in (floor_k, floor_k + 1)]
    k = min(candidates, key=lambda j: Fraction((b + db*j)**2, a + da*j))
    n = base + k
    A, B, C = gamma(q, n)
    assert (A, B, C) == (a + da*k, b + db*k, c)
    disc = B*B - 4*A*C
    print(json.dumps({
        "violates": disc < 0,
        "parameters": f"rank=5, prime q={q}, retained points n={n} of {total}",
        "value": f"A={A}, B={B}, C={C}, B^2-4AC={disc}, "
                 f"B^2/(4AC)={Fraction(B*B, 4*A*C)}",
        "construction": f"Column matroid over F_{q}. Normalize each projective "
                        f"point in F_{q}^5 to first nonzero coordinate 1. Keep all "
                        f"points with a zero coordinate, then the first {k} further "
                        f"points (1,a,b,c,d) in lexicographic order on residues "
                        f"1 through {q-1}. Independence is linear independence."
    }))


if __name__ == "__main__":
    main()
