import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = Poly(1, x, domain=ZZ)
ZERO = Poly(0, x, domain=ZZ)


def polynomial(coefficients):
    return Poly.from_list(list(reversed(coefficients)), x, domain=ZZ)


def block_laws(word, previous_bit):
    """For each starting row r, compute A[r], B[r] with g[r] = A[r] + B[r]*g_next."""
    p = len(word)
    h = tuple(i - int(b == "B") for i, b in enumerate(word, 1))

    # In a recurrent partition of necklace length m, row i has size m-h[i].
    # After t moves an untouched row has gained t. The new partition length
    # equals the size just played, so the next height can exceed the last by
    # at most 2. The initial fictitious height is minus the preceding bit.
    # This is exact at any fixed depth d for m > 2*d+2: newly made 1's have
    # size at most d, while playable sizes are at least m-d-1.
    @lru_cache(None)
    def walks(mask, last):
        counts = [1] + [0] * bin(mask).count("1")
        seen = None
        for i, v in enumerate(h):
            if v > last + 2:
                break
            bit = 1 << i
            if mask & bit and v != seen:
                seen = v  # Equal-sized rows give the same predecessor.
                for j, count in enumerate(walks(mask ^ bit, v), 1):
                    counts[j] += count
        return tuple(counts)

    # The final row is a gate: its preceding bead is B and the next
    # block starts with W. Hence h[p+1]-h[p-1]=3 (one-based indices).
    # No walk can bypass the gate to enter the next block. Once the gate
    # is used, all later-block moves form one substring immediately after
    # it: returning to any earlier row makes re-entry impossible.
    assert word[-2] == "B" and word[0] == "W"
    gate = 1 << (p - 1)
    a, b = [], []
    for r in range(p):
        mask = (1 << p) - (1 << r)
        last = h[r - 1] if r else -previous_bit
        without = polynomial(walks(mask ^ gate, last))
        total = polynomial(walks(mask, last))
        a.append(without)
        # Each local walk using the gate admits an arbitrary next-block
        # walk inserted there, including the empty walk. Deletion of that
        # substring recovers the local walk uniquely.
        b.append(total - without)
    walks.cache_clear()
    return a, b


def reduced_series(laws, copies=1):
    a, b = laws
    # At block boundaries g_next = g[0] = a[0]/(1-b[0]).
    den = ONE - b[0]
    forest_num = sum(a, ZERO) * den + sum(b, ZERO) * a[0]

    # Reverse walks of length d from all cycle vertices count partitions
    # of level <= d exactly once: the forward d-step walk is unique.
    num = copies * (ONE - X) * forest_num
    common = num.gcd(den)
    num, den = num.exquo(common), den.exquo(common)
    return (-num, -den) if den.nth(0) < 0 else (num, den)


def least_violating_length(known_upper_bound):
    # Finite minimality check only; it is not used to select the family.
    for p in range(3, known_upper_bound):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            if any(w[i:] + w[:i] <= w for i in range(1, p)):
                continue  # Keep exactly one rotation of each primitive word.
            # Such a cut exists: otherwise the bits two apart are equal
            # everywhere (by cyclicity), contradicting primitivity for p>=3.
            i = next(i for i in range(p)
                     if w[i] == "W" and w[(i - 2) % p] == "B")
            block = w[i:] + w[:i]
            laws = block_laws(block, int(block[-1] == "B"))
            if reduced_series(laws)[1].degree() != p:
                return p
    return known_upper_bound


def main():
    n = 200
    laws = block_laws("WBWBW", 0)
    # Check every possible interface, not just those in one finite word.
    for preceding in (0, 1):
        for ending in "BW":
            assert block_laws("WBWB" + ending, preceding) == laws

    num, den = reduced_series(laws, copies=n)
    degree = int(den.degree())
    assert den == ONE - X**3 - 4*X**4 - 6*X**5
    least = least_violating_length(10)
    print(json.dumps({
        "violates": degree != 5*n,
        "parameters": f"n={n}, |P|={5*n}",
        "value": (f"reduced H_P=({num.as_expr()})/({den.as_expr()}); "
                  f"denominator degree={degree}; least violating length={least}"),
        "construction": f"Cyclic word: {n-1} copies of WBWBB followed by WBWBW."
    }))


if __name__ == "__main__":
    main()
