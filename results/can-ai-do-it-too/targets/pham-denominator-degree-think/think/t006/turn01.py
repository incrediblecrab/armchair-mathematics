import json
from itertools import product
from math import comb

from sympy import Poly, Symbol, ZZ

z = Symbol("x")
X = Poly(z, z, domain=ZZ)
ONE = X**0
ZERO = ONE - ONE
MON = (ONE, X, X**2)
DEAD = (0, 0)


def bit(w, j):
    return int(w[(j - 1) % len(w)] == "B")


def capacity(w, h):
    # Rows with j-b_j = h come from j=h or j=h+1.
    return 1 - bit(w, h) + bit(w, h + 1)


def scan(w, lo, hi, initial, root=False):
    # In the rotation starting after s, old row j has size kp+s-(j-b_j).
    # Each reversal adds 1 to surviving rows, and its new partition length
    # is the removed row's old size. Thus consecutive removed coordinates
    # satisfy h_next <= h_last+2, with virtual first predecessor s-b_s.
    # At any fixed depth d these coordinates are bounded by s+2d. Newly
    # created rows have size <= d, so cannot be played for large k.
    sentinel = lo - bit(w, lo) if root else None
    dp = {initial: ONE}
    for h in range(lo, hi + 1):
        cap = bit(w, h + 1) if root and h == lo else capacity(w, h)
        start_slot = int(sentinel is not None and h <= sentinel + 2)
        nxt = {}
        for (a, b), f in dp.items():
            # Insert copies of the new maximum h into an already legal word.
            # Its slots are after selected h-2 or h-1 values, or at the start
            # if legal. Deleting all maxima recovers the old word uniquely.
            slots = a + b + start_slot
            for c in range(cap + 1 if slots else 1):
                term = f if c == 0 else f * MON[c] * comb(slots + c - 1, c)
                key = (b, c)
                nxt[key] = nxt.get(key, ZERO) + term
        dp = nxt
    return dp


def split(dp, gate):
    assert set(dp) <= {DEAD, gate}
    return dp.get(DEAD, ZERO), dp.get(gate, ZERO)


def root_terms(w, intervals, gate):
    stopped = active = ZERO
    for s, end in intervals:
        assert end >= s + 2  # no start slot beyond the cut
        u, v = split(scan(w, s, end, DEAD, root=True), gate)
        stopped += u
        active += v
    return stopped, active


A, E = "WWBBB", "WWWBB"
GATE = (1, 0)


def family_fraction(r):
    assert r >= 2
    # Block capacities are (1,2,1,1,0) or (1,1,2,1,0). At the final
    # hole the only live state is (1,0). From a live cut, using anything
    # in the next block requires its first row. The two interior values
    # then admit L[k] words of length k in either order of capacities.
    # The last singleton, if used, has exactly k insertion slots.
    L = ONE + 2*X + 3*X**2 + 3*X**3
    D, T = ONE + X*L, X**3 * L.diff()
    for w in (A, E):
        assert split(scan(w, 1, 5, GATE), GATE) == (D, T)

    # Every live cut therefore has the same completion series F=D+T*F.
    # Group rotations by their current and next blocks. The end of that
    # pair is a safe cut for each of the five starting offsets.
    C = S = ZERO
    for pair, count in ((A+A, r-2), (A+E, 1), (E+A, 1)):
        u, v = root_terms(pair, ((s, 10) for s in range(5)), GATE)
        C += count*u
        S += count*v

    # C+S*F counts all reverse walks from the recurrent roots. Walks
    # beginning with the unique cycle edge contribute x times that same
    # series after summing rotations. All remaining walks count levels.
    q = ONE - T
    n = (ONE - X) * (C*q + S*D)
    g = n.gcd(q)
    n, q = n.exquo(g), q.exquo(g)
    if q.nth(0) < 0:
        n, q = -n, -q
    assert n.nth(0) == 5*r and q == ONE - T

    # In fact q is irreducible: its monic reciprocal has no integer root
    # and factors mod 2 into irreducibles of degrees 1 and 4. Its positive
    # root in (0,1) cannot cancel since S and D are positive there.
    return n, q


def minimum_degree_at_length(p):
    # Finite minimality check, independent of the family construction.
    best = p
    for letters in product("BW", repeat=p):
        w = "".join(letters)
        if any(w >= w[j:] + w[:j] for j in range(1, p)):
            continue  # retain exactly one rotation of each primitive word

        # A nonalternating primitive word has BBW or BWW cyclically.
        # Either gives a cut with just one possible nondead state.
        cut, gate = next(
            (j, g) for j in range(p)
            for g in [(capacity(w, j-1), capacity(w, j))]
            if g in ((1, 0), (0, 1))
        )
        D, T = split(scan(w, cut+1, cut+p, gate), gate)
        assert T.degree() == p  # selecting every row attains this degree
        intervals = ((s, s+2 + (cut-s-2) % p) for s in range(p))
        _, S = root_terms(w, intervals, gate)

        # Modulo 1-T the numerator is (1-x)*S*D. A degree drop is
        # equivalent to this polynomial and 1-T having nonconstant gcd.
        lost = int((ONE-T).gcd((ONE-X)*S*D).degree())
        best = min(best, p-lost)
    return best


def coeffs(f):
    return [int(f.nth(j)) for j in range(int(f.degree()) + 1)]


r = 10**6
num, den = family_fraction(r)
assert family_fraction(2)[1] == den
small = {p: minimum_degree_at_length(p) for p in range(3, 10)}
least = min([10] + [p for p, degree in small.items() if degree < p])
degree = int(den.degree())

print(json.dumps({
    "violates": degree < 5*r,
    "parameters": f"r={r}; |P|={5*r}",
    "value": (f"reduced denominator degree={degree}; "
              f"numerator coefficients ascending={coeffs(num)}; "
              f"denominator coefficients ascending={coeffs(den)}; "
              f"smallest violating length={least}"),
    "construction": f"Cyclic word: {r-1} copies of WWBBB followed by one WWWBB."
}))
