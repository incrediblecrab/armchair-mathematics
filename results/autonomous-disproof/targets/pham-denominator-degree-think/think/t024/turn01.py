import json
from functools import lru_cache
from itertools import product

import sympy as sp

x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.ZZ)
ONE, ZERO = X**0, X - X


# Cut the recurrent word just after index t. In a staircase of length M,
# original row j has height M+t-a_j, where a_j=j-b_j. The first play
# requires a_j <= a_t+2 because the root has M-1+b_t positive rows.
# After a play the new length is the height played, and every surviving
# row gains one. Thus each subsequent play requires a_next <= a_prev+2.
# At fixed depth d the labels reached are at most a_t+2d. Newly created
# rows have height at most d and cannot be played for sufficiently large M.
# This gives the coefficientwise limit directly from the finite reverse rule.

@lru_cache(None)
def local(last, prev, rows):
    """Count local words, and local words with a marked exit opportunity."""
    words, marks = ONE, ZERO
    for j, a in enumerate(rows):
        if a > prev + 2:
            break
        if j and a == rows[j - 1]:
            continue  # Equal heights give the same predecessor partition.
        u, v = local(last, a, rows[:j] + rows[j + 1:])
        words += X * u
        marks += X * v
    if prev == last:
        marks += words  # Mark the cut here, before any remaining play.
    return words, marks


def block_data(word):
    # The boundary B|W is a missing label. In these coordinates the last
    # label is p-1 and the next block starts at p+1. Crossing therefore
    # requires exactly the transition p-1 -> p+1.
    p = len(word)
    bits = (1,) + tuple(int(c == "B") for c in word)
    a = tuple(j - b for j, b in enumerate(bits))
    cuts = [local(p - 1, a[t], a[t + 1:]) for t in range(p)]
    U = sum((u for u, _ in cuts), ZERO)
    I = sum((i for _, i in cuts), ZERO)
    T = cuts[0][0] - ONE  # Nonempty local words upon entering a fresh block.
    F = cuts[0][1]        # Fresh-block words with a marked exit.
    return U, I, T, F


def reduced(U, I, T, F):
    # Use boundaries where the exit or the next entrance is a singleton.
    # Such a boundary cannot be crossed upward twice. Plays in later
    # blocks form one contiguous interval, inserted at a marked exit.
    # On return, every remaining lower label is accessible. Erasing or
    # inserting this interval is a bijection, including when there is no
    # return. Thus the nonempty fresh continuation J satisfies J=T+F*J
    # when all fresh blocks have the same T,F. All root walks sum to U+I*J.
    D = ONE - F
    # A length-d walk from the recurrent set counts each partition of
    # level <= d exactly once: its forward trajectory is unique.
    N = (ONE - X) * (U * D + I * T)
    common = N.gcd(D)
    N, D = N.exquo(common), D.exquo(common)
    if D.nth(0) < 0:
        N, D = -N, -D
    return N, D


UA, IA, T, F = block_data("WWBBB")
UB, IB, TB, FB = block_data("WWWBB")
assert (T, F) == (TB, FB)
assert F == 2*X**3 + 6*X**4 + 9*X**5
# For every m, I*T is positive at the real root of 1-F in (0,1).
# Hence this irreducible denominator cannot cancel.
assert (ONE - F).is_irreducible


def certificate(m):
    return reduced((m - 1)*UA + UB, (m - 1)*IA + IB, T, F)


def least_violating_length(known_length):
    # Bounded minimality certificate only; the large family needs no search.
    # For any shorter primitive word, take one whole period as its block.
    # A safe B|W boundary exists: if none had BB on the left or WW on
    # the right, every run would have length one, giving period two.
    for p in range(3, known_length):
        for beads in product("BW", repeat=p):
            w = "".join(beads)
            if any(w[j:] + w[:j] <= w for j in range(1, p)):
                continue  # Keep the strict minimum rotation of primitive words.
            j = next(j for j in range(p)
                     if w[j - 1] == "B" and w[j] == "W"
                     and (w[j - 2] == "B" or w[(j + 1) % p] == "W"))
            _, d = reduced(*block_data(w[j:] + w[:j]))
            if d.degree() != p:
                return p
    return known_length


m = 1_000_000
N, D = certificate(m)
assert certificate(2)[1].degree() == 5
least = least_violating_length(10)
print(json.dumps({
    "violates": D.degree() != 5*m,
    "parameters": f"m={m}, |P|={5*m}",
    "value": (f"reduced denominator degree={D.degree()}; "
              f"H_P=({N.as_expr()})/({D.as_expr()}); "
              f"least violating necklace length={least}"),
    "construction": f"Concatenate {m-1} copies of WWBBB and one WWWBB; read cyclically."
}))
