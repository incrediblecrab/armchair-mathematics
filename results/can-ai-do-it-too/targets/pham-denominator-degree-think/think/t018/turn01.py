import json
from itertools import product
from math import comb

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ZERO, ONE = X - X, X**0
POW = (ONE, X, X**2)
GATES = ((1, 0), (0, 1))


def capacities(w):
    # Rank r = i-b_i can come from i=r or i=r+1.
    return tuple(1 - a + b for a, b in zip(w, w[1:] + w[:1]))


def scan(caps, initial, front_through, gate):
    """Count legal rank words by length and by the last two multiplicities.

    With staircase length M, after d reverse moves an original row of
    rank s has size M+d-s. If the preceding move played rank t, the
    partition now has M+d-1-t rows. Thus s <= t+2 is exact. Newly
    created ones have size at most d and cannot play at fixed d as
    M tends to infinity. Equal ranks give just one reverse move.

    Insert all copies of the new largest rank into a lower-rank word.
    They can go after occurrences of either preceding rank, or at the
    front if the initial move allows it. Deleting them recovers a legal
    word: the next smaller rank is also reachable from their predecessor.
    Hence distributing n identical copies among the slots is bijective.
    """
    dp = {initial: ONE}
    for r, cap in enumerate(caps):
        nxt = {}
        for (u, v), weight in dp.items():
            slots = u + v + int(r <= front_through)
            for n in range(cap + 1):
                if n and not slots:
                    break
                key = (v, n)
                term = weight if not n else (
                    weight * POW[n]
                ).mul_ground(comb(slots + n - 1, n))
                nxt[key] = nxt.get(key, ZERO) + term
        dp = nxt
    assert set(dp) <= {(0, 0), gate}
    return dp.get((0, 0), ZERO), dp.get(gate, ZERO)


def block_stats(w):
    c = capacities(w)
    gate = c[-2:]
    assert gate in GATES

    # At this cut either both counts vanish (no extension), or the
    # state is exactly 'gate'. Thus the tail series satisfies
    # Z_here = A + T*Z_next, including the empty extension.
    A, T = scan(c, gate, -1, gate)

    # Sum the initial fragments for roots starting at each bead.
    # At a root the length is M-1+b_0, so the first rank is <= 2-b_0.
    # Rank zero has only b_1 copies because row i=0 does not exist.
    a = t = ZERO
    for j, first_bit in enumerate(w):
        bound = 2 - w[j - 1]
        assert len(w) - j >= bound  # no front slot beyond this cut
        stop, reach = scan((first_bit,) + c[j:], (0, 0), bound, gate)
        a += stop
        t += reach
    return A, T, a, t


def reduced_den(A, T, a, t):
    # When all blocks share (A,T), their tail series is A/(1-T).
    # All unpruned paths sum to a+t*A/(1-T). Paths starting with a
    # cycle edge contribute x times that same sum over all roots;
    # every other path counts its endpoint at its actual level.
    Q = ONE - T
    N = (ONE - X) * (a * Q + t * A)
    D = Q.exquo(Q.gcd(N))
    return D if D.eval(0) == 1 else -D


def smallest_length(known):
    # Finite minimality certificate only; not used to find the family.
    # Every primitive word of length >=3 has a run of length >=2.
    # At the BW boundary of such a run the missing rank has a unique
    # rank immediately before or after it, giving one of the two gates.
    for p in range(3, known):
        for w in product((0, 1), repeat=p):
            if any(w[i:] + w[:i] <= w for i in range(1, p)):
                continue  # retain exactly the strictly least rotations
            c = capacities(w)
            k = next(i + 1 for i in range(p) if (c[i-1], c[i]) in GATES)
            if reduced_den(*block_stats(w[k:] + w[:k])).degree() < p:
                return p
    return known


def main():
    U, V = (0, 0, 1, 1, 1), (0, 0, 0, 1, 1)
    A, T, au, tu = block_stats(U)
    B, S, av, tv = block_stats(V)
    assert (A, T) == (B, S)
    assert T == 2*X**3 + 6*X**4 + 9*X**5

    # Both block types have the same first and last bits, so their
    # initial-fragment counts are valid at mixed boundaries as well.
    def denominator(m):
        return reduced_den(A, T, (m-1)*au + av, (m-1)*tu + tv)

    # In fact 1-T is irreducible: its reciprocal is monic with no
    # integer root, and mod 2 factors into a linear and an irreducible
    # quartic. Its positive root in (0,1) cannot cancel since A and
    # the summed reach polynomial are strictly positive there.
    assert denominator(2) == ONE - T
    m = 10**9
    D = denominator(m)
    degree = int(D.degree())
    least = smallest_length(2 * len(U))
    print(json.dumps({
        "violates": degree < 5*m,
        "parameters": f"m={m}, |P|={5*m}",
        "value": (f"reduced denominator degree={degree}; D={D.as_expr()}; "
                  f"smallest violating length in scope={least}"),
        "construction": f"Cyclic word (WWBBB)^{m-1}(WWWBB), W=0, B=1",
    }))


if __name__ == "__main__":
    main()
