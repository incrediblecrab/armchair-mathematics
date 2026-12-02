import json
from itertools import combinations


def gaussian(n, k, q):
    v = 1
    for i in range(1, k + 1):
        v = v * (q ** (n - k + i) - 1) // (q**i - 1)
    return v


def gamma(q, n):
    def flags(ranks):
        count, prev = 1, 0
        for r in ranks:
            # Above a fixed flat, count superspaces in the quotient.
            count *= n if r == 1 else gaussian(5 - prev, r - prev, q)
            prev = r
        return count

    def beta(ranks):
        return sum(
            (-1) ** (len(ranks) - k) * flags(subset)
            for k in range(len(ranks) + 1)
            for subset in combinations(ranks, k)
        )

    # Theorem 4.9: omit a stable subset of {1,2,3} from {1,2,3,4}.
    full = (1, 2, 3, 4)
    A = beta(full)
    B = sum(beta(tuple(r for r in full if r != i)) for i in (1, 2, 3))
    C = beta((2, 4))
    return A, B, C


def main():
    q = 65537  # prime
    m = (q**4 - 1) // (q - 1)
    N = 1 + q * m

    # Expanding the flag sums above, with s = n - m, gives
    # A = q^6 s, B = b s + d, C = q^2 m^2.
    b = q**2 * (m + q * (q + 1)**2)
    d = q**6 * m + q**4 * ((q*q + q + 1)**2 + 1)

    # In fact b > q^2 m and d > q^6 m for every q, so
    # (b s + d)^2 >= 4 b d s > 4 A C whenever s > 0.
    # To come closest, minimize B^2/(AC). Its variable part is
    # proportional to b^2 s + d^2/s. Compare the integers around d/b.
    t = d // b
    s = t + int(b*b*t*(t + 1) < d*d)

    # Retain all coordinate hyperplanes. A line not contained in one
    # meets them in at least two distinct points: they have no common
    # projective point. Thus every line, and hence every higher
    # subspace, is spanned by retained points.
    core = N - (q - 1)**4
    n = m + s
    assert core <= n <= N  # the unconstrained integer optimum is feasible
    extra = n - core

    A, B, C = gamma(q, n)
    assert (A, B, C) == (q**6 * s, b * s + d, q**2 * m*m)
    delta = B*B - 4*A*C
    print(json.dumps({
        "violates": delta < 0,
        "parameters": f"q={q}, retained_points={n}",
        "value": str(delta),
        "construction": (
            f"Restrict the projective point matroid of F_{q}^5 to all "
            "points with a zero coordinate, together with the first "
            f"{extra} points (1,a,b,c,d) in lexicographic order on "
            f"(a,b,c,d) in {{1,...,{q-1}}}^4. Rank is linear-span dimension."
        ),
    }))


if __name__ == "__main__":
    main()
