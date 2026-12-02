import json
from functools import lru_cache
from itertools import product

import sympy as sp

x = sp.Symbol("x")


def poly(coeffs):
    return sp.Poly.from_list(coeffs[::-1], x, domain=sp.QQ)


ONE = poly([1])
PRUNE = poly([1, -1])


def tile_stats(word):
    """
    Return A, T, S. A path entering this tile from the left has series
    F = A + T*F_next, counting the mandatory entry play in A and T.
    Summed over virtual starts in this tile, the unpruned root series
    is C + S*F_next for a polynomial C not needed for the denominator.
    """
    assert word[-1] == "B" and word[0] == "W"
    assert word[-2] == "B" or word[1] == "W"

    # From the definitions: for m beads, after s reverse plays an unused
    # original row has size m-h_i+s. The current length is m-h_last+s-1,
    # also at s=0 with virtual h_last=-b_m (B=1, W=0, rows 1-based).
    # Playability is therefore exactly h_i <= h_last+2. At fixed depth d,
    # h_last <= 2d, and newly appended rows have size <= d; for m>2d+2
    # none can be played. Thus these path counts are limiting coefficients.
    # Translating all heights by a constant lets each tile start at zero.
    h = tuple(i - int(c == "B") for i, c in enumerate(word))
    end = h[-1]
    p = len(h)

    @lru_cache(None)
    def paths(rem, last, k):
        # Counts with k local plays: (no excursion, one marked excursion).
        # The next tile starts at end+2. Crossing consumes the exit and
        # entry, at least one of which is unique at our chosen cut. Once
        # a path returns to this tile it therefore cannot cross again.
        plain = int(k == 0)
        marked = 0
        if k:
            for j, v in enumerate(rem):
                if v > last + 2:
                    break
                if j and v == rem[j - 1]:
                    continue  # Equal partition parts give the same move.
                u, t = paths(rem[:j] + rem[j + 1:], v, k - 1)
                plain += u
                marked += t
        if last == end:
            # Put the excursion here. On return from the right, *every*
            # remaining local height is reachable as the first suffix play.
            marked += paths(rem, end + 1, k)[0]
        return plain, marked

    a, t, s = ([0] * (p + 1) for _ in range(3))
    for j, last in enumerate(h):
        rem = h[j + 1:]
        for k in range(len(rem) + 1):
            plain, marked = paths(rem, last, k)
            s[k] += marked  # Virtual preceding bead j, not a counted play.
            if j == 0:
                a[k + 1] = plain   # Actual entry play, counted once.
                t[k + 1] = marked
    paths.cache_clear()
    return poly(a), poly(t), poly(s)


def reduced_denominator(a, t, s):
    # When all tiles share A,T, the unique formal solution is F=A/(1-T).
    # Across all roots, unpruned paths of length d count states of level
    # <= d: each has a unique forward path of length d to a cycle element.
    # First differences give H=(1-x)(C+S*F). Thus C drops out of the gcd.
    d = ONE - t
    common = d.gcd(PRUNE * s * a)
    den = d.exquo(common)
    return den.mul_ground(sp.S.One / den.nth(0))


def smallest_failing_length(known_failure):
    # Only the minimality certificate enumerates necklaces. Treat an entire
    # shorter period as one tile. Its T has degree p (play all rows in
    # order, then cross), so failure is exactly positive gcd degree.
    for p in range(3, known_failure):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            if any(w >= w[j:] + w[:j] for j in range(1, p)):
                continue  # Keep precisely the least rotation of primitives.
            # A B->W gap has width two. If every such gap had both ends
            # doubled, every run would have length one, giving period two.
            i = next(i for i in range(p)
                     if w[i - 1] == "B" and w[i] == "W"
                     and (w[i - 2] == "B" or w[(i + 1) % p] == "W"))
            if reduced_denominator(*tile_stats(w[i:] + w[:i])).degree() < p:
                return p
    return known_failure


def main():
    a, t, s1 = tile_stats("WWBBB")
    a2, t2, s2 = tile_stats("WWWBB")
    assert (a, t) == (a2, t2)

    def denominator(q):
        return reduced_denominator(a, t, (q - 1) * s1 + s2)

    assert denominator(2).degree() < 10
    smallest = smallest_failing_length(10)
    q = 10**6
    den = denominator(q)
    degree = int(den.degree())
    print(json.dumps({
        "violates": degree < 5 * q,
        "parameters": f"q={q}, |P|={5*q}",
        "value": (f"reduced denominator={den.as_expr()}, degree={degree}; "
                  f"smallest violating primitive length={smallest}"),
        "construction": ("Concatenate q-1 copies of WWBBB and one copy of "
                         "WWWBB, then take the cyclic rotation class; "
                         "W=white, B=black.")
    }))


if __name__ == "__main__":
    main()
