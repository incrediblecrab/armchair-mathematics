```python
import time

DEADLINE = time.monotonic() + 870  # Leave time to emit the final JSON.

import json
from fractions import Fraction
from itertools import product
from math import prod


class Deadline(Exception):
    pass


def guard():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def timed(iterable):
    for item in iterable:
        guard()
        yield item


SITES = "ABCWXYZ"
POINTS = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
          (1, 0, 1), (0, 1, 1), (1, 1, 1))
ROWS = tuple((1,) + point for point in POINTS)
REF = (1, 0, 0, 0)
# Bra copy t takes its value at site i from ket copy (t + SHIFT[i]) mod 3.
SHIFT = (0, 1, 1, 1, 2, 2, 2, 0)  # R,A,B,C,W,X,Y,Z


def mask_of(names):
    return sum(1 << SITES.index(s) for s in names)


LINES = tuple(map(mask_of, ("ABW", "ACX", "BCY", "AYZ", "BXZ", "CWZ", "WXY")))
WXY, ABCZ = mask_of("WXY"), mask_of("ABCZ")


def authorized(pattern, mask):
    # Strict reading: NF overrides precisely these two masks, not their closures.
    if pattern == "NF" and mask in (WXY, ABCZ):
        return mask == ABCZ
    return any(mask & line == line for line in LINES)


def allowed(pattern, d):
    return ((pattern == "F" and d >= 4 and d & (d - 1) == 0) or
            (pattern == "NF" and d >= 3 and d % 2 == 1))


def image_order(rows, p, q):
    """Cardinality of the matrix image over Z/q, where q is a power of p."""
    a = [list(row) for row in rows]
    order = 1
    while q > 1 and a and a[0]:
        guard()
        pivot = next(((i, j) for i, row in enumerate(a)
                      for j, x in enumerate(row) if x % p), None)
        if pivot is None:
            # Multiplication by p embeds the image modulo q/p into Z/q.
            a = [[x // p for x in row] for row in a]
            q //= p
            continue
        i, j = pivot
        v = a.pop(i)
        inv = pow(v[j], -1, q)
        # Split off one surjective coordinate using invertible operations.
        for i, row in enumerate(a):
            k = row[j] * inv % q
            a[i] = [(x - k * v[h]) % q for h, x in enumerate(row) if h != j]
        order *= q
    return order


def projection(rows, p, factors):
    return prod(image_order(rows, p, q) for q in factors)


def name(factors):
    return "x".join("C" + str(q) for q in factors)


def projection_pass(pattern, d, p, factors, log):
    # The purified state is uniform on the subgroup H of all eight-site
    # evaluation words. |H|=D^4. Physical words alone determine the affine
    # function: r=A+B-W, and r,A,B,C determine the three slopes. Thus the
    # D logical basis states are orthonormal and the reference is maximally mixed.
    #
    # At a cut J|K the amplitude matrix splits into equal all-ones blocks
    # on cosets. Its nonzero Schmidt coefficients are equal and its rank is
    # |proj_J H| |proj_K H| / |H|. Independence of R and S is equivalent to
    # entropy additivity, hence rank(T) = D*rank(S), where T complements S
    # on the physical sites. Exact recovery on S is equivalent to privacy of T.
    tag = f"{pattern} D={d} {name(factors)}"
    failures = 0
    log.append(tag + ": no projection masks completed")
    for mask in timed(range(128)):
        s = tuple(row for i, row in enumerate(ROWS) if mask & (1 << i))
        t = tuple(row for i, row in enumerate(ROWS) if not mask & (1 << i))
        rank_s_scaled = projection(s, p, factors) * projection((REF,) + t, p, factors)
        rank_t_scaled = projection(t, p, factors) * projection((REF,) + s, p, factors)
        recovers = rank_s_scaled == d * rank_t_scaled
        private = rank_t_scaled == d * rank_s_scaled
        want = authorized(pattern, mask)
        failures += (recovers, private) != (want, not want)
        log[-1] = f"{tag}: projection masks 0..{mask}, {failures} mismatches"
    return failures == 0


def matching_matrix():
    # Variables are four affine coefficients for each of three ket and
    # three bra copies. A row equates one permuted ket entry to its bra entry.
    matrix = []
    for t in range(3):
        for v, shift in zip((REF,) + ROWS, SHIFT):
            row = [0] * 24
            k = 4 * ((t + shift) % 3)
            b = 12 + 4 * t
            row[k:k + 4] = v
            row[b:b + 4] = [-x for x in v]
            matrix.append(row)
    return matrix


def matching_count(matrix, p, factors):
    # Dividing by D^12 gives the normalized three-copy contraction (six
    # amplitudes of size D^-2). Sitewise copy permutations commute with
    # U_i^{tensor 3}. The reference permutation is identity, so this is an
    # invariant of the physical projector P/D, independent of logical basis.
    return prod(q**24 // image_order(matrix, p, q) for q in factors)


# Independent verifier: enumerate physical basis strings, not matrix images.
# Site labels are mixed-radix integers, first cyclic factor least significant.
def word(factors, r, a, b, c):
    """Physical word with specified values at the origin and the three axes."""
    w = x = y = z = 0
    stride = 1
    for q in factors:
        rr, aa, bb, cc = r // stride, a // stride, b // stride, c // stride
        w += stride * ((aa + bb - rr) % q)
        x += stride * ((aa + cc - rr) % q)
        y += stride * ((bb + cc - rr) % q)
        z += stride * ((aa + bb + cc - 2 * rr) % q)
        stride *= q
    return a, b, c, w, x, y, z


def verify_decoders(pattern, d, factors, log):
    if prod(factors) != d or not allowed(pattern, d):
        raise ValueError("witness outside the dimension domain")
    tag = f"{pattern} D={d} {name(factors)}"
    log.append(tag + ": no direct decoder masks completed")
    for mask in timed(range(128)):
        good = mask if authorized(pattern, mask) else 127 ^ mask
        bad = 127 ^ good
        for r in timed(range(1, d)):
            shift_exists = False
            for a, b, c in timed(product(range(d), repeat=3)):
                w = word(factors, r, a, b, c)
                support = sum(1 << i for i, v in enumerate(w) if v)
                if support & good == 0:
                    raise ArithmeticError(f"{tag}: logical labels collide on mask {good}")
                if support & bad == 0:
                    shift_exists = True
            if not shift_exists:
                raise ArithmeticError(f"{tag}: missing decoder shift on mask {good}")
        # By subtraction of words, no collision means good's string determines
        # r. Choose a verified word h_r zero on bad (h_0=0). The isometry on
        # good taking |s> to |r>|s-h_r[good]> sends every logical basis state
        # to |r> tensor the SAME residual state: translation bijects its sum
        # with the r=0 sum and fixes bad. This decodes all superpositions and
        # makes bad constant, hence not authorized since D>1.
        log[-1] = f"{tag}: direct decoder masks 0..{mask}"


def columns(d):
    for x, y in timed(product(range(d), repeat=2)):
        yield (0, x, y)


def direct_matching_count(factors, d):
    # Expand the contraction in the computational basis. Subtracting ket
    # copy zero's affine word from ALL copies commutes with the permutations.
    # This fixes that ket to zero with exactly D^4 preimages per tuple.
    count = 0
    for r in columns(d):
        for a in columns(d):
            for b in columns(d):
                # W is already determined without C. Prune only explicit
                # mismatches; every surviving full tuple is checked below.
                if any(word(factors, r[t], a[(t + 1) % 3], b[(t + 1) % 3], 0)[3]
                       != word(factors, r[(t + 2) % 3], a[(t + 2) % 3],
                               b[(t + 2) % 3], 0)[3] for t in (0, 1)):
                    continue
                for c in columns(d):
                    ket = tuple(word(factors, r[t], a[t], b[t], c[t]) for t in range(3))
                    for t in range(3):
                        permuted = (ket[(t + 1) % 3][:3] + ket[(t + 2) % 3][3:6]
                                    + ket[t][6:])
                        # R is unchanged; R and the three axis values specify
                        # the only possible bra word in the affine sum.
                        if permuted != word(factors, r[t], *permuted[:3]):
                            break
                    else:
                        count += 1
    return count * d**4


def search(log):
    # All finite abelian group types in the allowed dimensions through nine,
    # smallest dimensions first. Only admitted codes of the same pattern and
    # dimension may be compared. At most three factor lists are retained.
    cases = (
        (3, 3, ((3,),)),
        (4, 2, ((4,), (2, 2))),
        (5, 5, ((5,),)),
        (7, 7, ((7,),)),
        (8, 2, ((8,), (4, 2), (2, 2, 2))),
        (9, 3, ((9,), (3, 3))),
    )
    matrix = matching_matrix()
    for d, p, types in timed(cases):
        pattern = "F" if p == 2 else "NF"
        admitted = []
        for f in timed(types):
            if prod(f) != d or not allowed(pattern, d):
                raise ValueError("invalid search case")
            if not projection_pass(pattern, d, p, f, log):
                continue
            for g in timed(admitted):
                counts = [matching_count(matrix, p, h) for h in (g, f)]
                log.append(f"{pattern} D={d} {name(g)} vs {name(f)}: "
                           f"three-copy counts {counts[0]} vs {counts[1]}")
                if counts[0] == counts[1]:
                    continue
                for h, expected in timed(zip((g, f), counts)):
                    verify_decoders(pattern, d, h, log)
                    if direct_matching_count(h, d) != expected:
                        raise ArithmeticError(f"direct contraction disagrees for {name(h)}")
                    log.append(f"{name(h)}: full contraction independently counted")
                return {
                    "D": d,
                    "pattern": pattern,
                    "sites": list(SITES),
                    "points_in_site_order": POINTS,
                    "subspace_definition": (
                        "For each listed group G (direct product of cyclic factors), "
                        "span the vectors indexed by r in G: D^(-3/2) times the sum "
                        "over u,v,w in G of the seven-site basis ket whose entry at "
                        "point (i,j,k) is r+i*u+j*v+k*w in G. Encode group elements "
                        "in mixed radix with the first factor least significant."
                    ),
                    "codes": [
                        {"cyclic_factors": h, "matching_count": n,
                         "normalized_contraction": str(Fraction(n, d**12))}
                        for h, n in zip((g, f), counts)
                    ],
                    "invariant": (
                        "Contract three ket and three bra copies of the purification "
                        "with r at R; bra site i of copy t equals ket site i of "
                        "copy (t+shift[i]) mod 3."
                    ),
                    "shifts_in_RABCWXYZ_order": SHIFT,
                }
            admitted.append(f)
    return None


def main():
    log = []
    witness = None
    try:
        witness = search(log)
        if witness is None:
            status = "none_found"
            note = "No unequal contraction was found among the admitted pairs tested."
        else:
            status = "counterexample"
            note = "Both subspaces have the required access pattern, but their site-unitary invariant differs."
    except Deadline:
        status = "none_found"
        note = "The wall-time guard stopped the search before a counterexample was verified."
    except Exception as exc:
        status = "error"
        note = f"The computation failed with {type(exc).__name__}: {exc}."
    checked = ("Affine cubes only, mask bits 0..6 = A,B,C,W,X,Y,Z; "
               + ("; ".join(log) if log else "no completed checks"))
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
