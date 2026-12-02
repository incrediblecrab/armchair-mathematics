import json
from itertools import product
from math import comb

from sympy import Matrix, Poly, symbols

x = symbols("x")


def count_words(capacities, cutoff, depth):
    # Initially q <= cutoff is legal. Subsequently q_next <= q_last + 2:
    # all surviving original rows gained one, and the new partition length
    # equals the size of the row just played. At fixed depth, newly created
    # ones are too small to play as the necklace power tends to infinity.
    #
    # Insert labels in increasing order. Copies of q can be distributed
    # after any q-1 or q-2, or at the start if q <= cutoff. Deleting all
    # copies of the largest label reverses this insertion uniquely.
    dp = {(0, 0, 0): 1}
    for q, cap in enumerate(capacities):
        nxt = {}
        for (a, b, d), ways in dp.items():
            slots = a + b + int(q <= cutoff)
            limit = min(cap, depth - d) if slots else 0
            for n in range(limit + 1):
                key = (b, n, d + n)
                factor = comb(slots + n - 1, n) if n else 1
                nxt[key] = nxt.get(key, 0) + ways * factor
        dp = nxt

    total, ending = [0] * (depth + 1), [0] * (depth + 1)
    for (_, n, d), ways in dp.items():
        total[d] += ways
        if n:
            ending[d] += ways  # Highest label was used, not necessarily last.
    return total, ending


def polynomial(coeffs):
    return sum(c * x**i for i, c in enumerate(coeffs))


def block_data(word):
    # Positions 1..5; the preceding block always ends in black.
    bits = [1] + [int(c == "B") for c in word]
    U = V = 0
    for j in range(5):
        caps = [0] * 5
        for i in range(j + 1, 6):
            caps[i - bits[i]] += 1
        # Starting after position j, the root length is M-1+bits[j],
        # and a row of label q has size M+j-q, for M the necklace length.
        total, ending = count_words(caps, j - bits[j] + 2, 5)
        u, v = polynomial(total), polynomial(ending)
        if j == 0:
            stop, bridge = u - 1, v
        U += u
        V += v
    return stop, bridge, U, V


A, F, U0, V0 = block_data("WWBBB")
A1, F1, U1, V1 = block_data("WWWBB")
assert (A, F) == (A1, F1)
assert F == 2*x**3 + 6*x**4 + 9*x**5
D = Poly(1 - F, x)

# Label 5 is absent; the only way to use the next block is across 4 -> 6.
# Both labels have capacity one. In the insertion count, the used 4 gives
# exactly the one initial slot for 6 that a fresh block would have.
# Thus the nonempty continuation series is T = A + F*T, in any block order.
# D has a positive root below 1; A and each V are positive there. That
# pole survives for every r, and irreducibility gives the exact degree.
assert D.is_irreducible and F.subs(x, 1) > 1


def certificate(r):
    U, V = (r - 1)*U0 + U1, (r - 1)*V0 + V1
    # Summing unpruned walks gives U + V*T. A level-h vertex occurs once
    # at every walk length >= h, since its forward trajectory is unique.
    # Multiplication by 1-x therefore recovers levels as defined in D_N.
    N = Poly((1 - x) * (U*D.as_expr() + V*A), x)
    common = N.gcd(D)
    return N.exquo(common), D.exquo(common)


def minimum_failing_length():
    # Finite minimality check only. By Theorem 1.2, after index 2p the
    # coefficient tail has reduced denominator degree e <= p. Its p-by-p
    # Hankel matrix has rank e: a dependence of order < e in this window
    # would extend throughout the tail by its recurrence, contradicting
    # reducedness. Thus a zero determinant decides failure exactly.
    for p in range(3, 10):
        depth = 4*p - 1
        for word in product((0, 1), repeat=p):
            rotations = {word[j:] + word[:j] for j in range(p)}
            if len(rotations) != p or word != min(rotations):
                continue
            walks = [0] * (depth + 1)
            for b in rotations:
                # q=i-b_i comes from i=q or i=q+1. No q>2*depth
                # is reachable within this coefficient window.
                caps = [b[0]] + [
                    1 - b[(q-1) % p] + b[q % p]
                    for q in range(1, 2*depth + 1)
                ]
                counts, _ = count_words(caps, 2 - b[-1], depth)
                walks = [a + c for a, c in zip(walks, counts)]
            levels = [walks[0]] + [
                walks[i] - walks[i-1] for i in range(1, depth + 1)
            ]
            hankel = Matrix(p, p, lambda i, j: levels[2*p + 1 + i + j])
            if hankel.det(method="domain-ge") == 0:
                return p
    assert certificate(2)[1].degree() < 10
    return 10


r = 10**6
num, den = certificate(r)
degree = int(den.degree())
print(json.dumps({
    "violates": degree < 5*r,
    "parameters": f"r={r}, |P|={5*r}",
    "value": (f"reduced H_P=({num.as_expr()})/({den.as_expr()}); "
              f"denominator degree={degree}; "
              f"minimum failing length={minimum_failing_length()}"),
    "construction": f"In cyclic order concatenate {r-1} copies of WWBBB "
                    "followed by one copy of WWWBB."
}))
