```python
#!/usr/bin/env python3
"""
Search Problem 6.30 using projective generator columns, up to arbitrary
coordinate permutation. No solver, data files, or network access are needed.

Pairing criterion: an h-dimensional message subspace D can be made diagonal
iff every column signature on D occurs an even number of times (including
signature zero). Pair equal signatures, then place the two members of each
pair in corresponding positions in the two halves. Equivalently, writing
U = D^perp in message-column space, each coset of U must have even occupancy.
If h = k_2(m,ceil(d/2)), the diagonal intersection cannot be larger.

The exceptional searches use published classification results, not an
assumption that a construction is the only optimum. The inputs from Kurz,
arXiv:2610.39870v2, are:
  * Lemma 27: the unique binary [99,8,>=48] code and its generator.
  * The [50,7,>=24] uniqueness result cited after Lemma 20.
  * The ordinary-code length values following Propositions 8 and 9:
    n_2(6,12)=26 and n_2(7,24)=50.
The independent verifier enumerates actual subcodes of every required
representative, not just the kernels tested by the projective search.

General characterization with the diagonal equality imposed: choose an
optimal half-code H, a difference space E <= F_2^m, and a linear lift
f:E -> F_2^m. The code consists of (f(z)+u, f(z)+u+z), u in H, z in E.
These are exactly the admissible codes if for each nonzero z,
  wt(z) + 2 min_{u in H} wt((f(z)+u) restricted outside supp(z)) >= d.
This follows by taking the kernel and image of (x,y) -> x+y. Changing f
modulo H has no effect. The largest codes are those maximizing dim(E)
over these choices. At a refuting pair below that maximum is exactly one.
"""

import time

DEADLINE = time.monotonic() + 870

import json
from collections import Counter
from itertools import combinations


class Deadline(Exception):
    pass


def timed(items):
    for item in items:
        if time.monotonic() >= DEADLINE:
            raise Deadline
        yield item


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


weight = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def griesmer(k, d):
    return sum(((d - 1) >> i) + 1 for i in range(k))


def span(basis):
    words = [0]
    for v in basis:
        words += [x ^ v for x in timed(words)]
    return words


def rows_from_columns(columns, k):
    return [sum(((v >> i) & 1) << j for j, v in timed(enumerate(columns)))
            for i in range(k)]


def flat_family(k):
    # Delete the nonzero points of disjoint 4-, 5-, and 3-spaces A,B,T
    # from the binary simplex. Vary e = dim(T intersect (A+B)).
    # Minimum distance is attained: a functional can be nonzero on all
    # three flats (their three annihilators together have size < 2^k).
    n = (1 << k) - 54
    d = (1 << (k - 1)) - 28
    m, t = n // 2, d // 2
    require(m >= 2 and 1 <= d <= n and n == 2 * m, "Flat-family domain")
    require(griesmer(k, d) == n and griesmer(k + 1, d) > n,
            "Flat-family ambient bound")
    require(griesmer(k - 1, t) > m, "Flat-family half bound")

    # A two-dimensional kernel has even fibers on the full vector space.
    # Modulo two, each deleted flat contributes zero if hit by the kernel,
    # and otherwise contributes its image's indicator. The indicators of
    # missed flats cannot cancel: the largest has more points than all the
    # smaller ones combined. This calculation includes the zero fiber,
    # since 1_V + 1_A + 1_B + 1_T is zero at the origin modulo two.
    # Thus a good plane has nonzero points x in A, y in B, x+y in T.
    good = []
    for e in range(4):
        basis = [((1 << i) | (1 << (4 + i))) if i < e
                 else 1 << (9 + i - e) for i in range(3)]
        third = set(span(basis))
        planes = sum((x ^ (y << 4)) in third
                     for x in range(1, 16) for y in timed(range(1, 32)))
        require(planes == (1 << e) - 1, "Flat intersection count")
        good.append(planes)

    # A good plane constructs a diagonal space of dimension k-2, proving
    # the matching half lower bound without assuming a table entry.
    require(any(good), "No certified optimal diagonal in flat family")


ROWS99 = (
    "111000000001111111111110111011111111111100011000000001111110010111110110100000011111100000001110000",
    "000111100001111111100001000111111111111000000111100001100001101111001011000000011110011111111110011",
    "000000011110000000011111000011111110000010011110011000011111100111000010110000011110000111001111111",
    "000111111110000111111110111000011110000000100111111111100111110100010110000100000001100000000110000",
    "111111111111111111111111000000000000000001011110000110000000011111111010001000011111111111000111100",
    "011001100110011001100111011001100110011111101010101011101110100001011010000010000111111001110111111",
    "001010101010101010101010001110101010101100110011010010101010110110111110000001000110000111110001100",
    "110010001101001011010110010000101111100110000011101110111001011011001100000000101010101011010010101",
)


def parent99():
    # The third row is written in indexed blocks below to preserve the
    # coordinate alignment of the printed matrix in Lemma 27.
    rows = list(ROWS99)
    rows[2] = (
        "000000011110000000011111000011111110000010011110011000011111100111"
        "000010010000011110000111001111111"
    )
    require(all(len(s) == 99 and set(s) <= {"0", "1"} for s in rows),
            "Malformed Lemma 27 generator")
    return [sum((int(s[j]) << i) for i, s in enumerate(rows))
            for j in range(99)]


def gf_mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11B
    return value


def parent50():
    # Shorten the fifth-power subgroup code over GF(256) at column 1.
    # A message orthogonal to that column has low bit zero.
    subgroup = set()
    for a in timed(range(1, 256)):
        square = gf_mul(a, a)
        subgroup.add(gf_mul(a, gf_mul(square, square)))
    require(1 in subgroup and len(subgroup) == 51, "Field construction")
    return [a >> 1 for a in sorted(subgroup) if a != 1]


def plane_search(columns, k, puncturing):
    # For an even parent of odd length, any doubled word of a puncture
    # extends by zero. Thus the deleted point p must belong to U. Adding
    # a virtual origin toggles precisely the fiber from which p is removed.
    odd = {v for v, count in Counter(columns).items() if count & 1}
    if puncturing:
        odd ^= {0}
    support = set(columns)
    found = 0
    tested = 0
    for a in timed(range(1, 1 << k)):
        derivative = odd ^ {x ^ a for x in odd}
        for b in timed(range(a + 1, 1 << k)):
            if (a ^ b) <= b:
                continue
            tested += 1
            if puncturing and not support.intersection((0, a, b, a ^ b)):
                continue
            if all((x ^ b) in derivative for x in derivative):
                found += 1
    require(tested == ((1 << k) - 1) * ((1 << k) - 2) // 6,
            "Incomplete plane enumeration")
    return tested, found


def rref_subspaces(r, h):
    # Canonical row bases of all h-spaces in F_2^r.
    for pivots in timed(combinations(range(r), h)):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p + 1, r) if j not in pivots]
        for bits in timed(range(1 << len(free))):
            basis = [1 << p for p in pivots]
            for b, (i, j) in enumerate(free):
                if bits & (1 << b):
                    basis[i] |= 1 << j
            yield basis


def direct_pairing(rows, n):
    # Split the actual coordinate positions by the bits of successive
    # codewords. An odd-sized block cannot be partitioned into pairs.
    blocks = [(1 << n) - 1]
    for word in rows:
        refined = []
        for block in blocks:
            ones = block & word
            if weight(ones) & 1:
                return False
            if ones:
                refined.append(ones)
            if ones != block:
                refined.append(block ^ ones)
        blocks = refined
    return True


def direct_verifier(rows, n, h, d, puncturing):
    for p in timed(range(n) if puncturing else (None,)):
        if p is None:
            current = rows[:]
            length = n
        else:
            low = (1 << p) - 1
            current = [(x & low) | ((x >> (p + 1)) << p) for x in rows]
            length = n - 1
        require(min(weight(w) for w in timed(span(current)[1:])) >= d,
                "Representative fails dimension or distance")

        # A doubled subcode lies in the even subcode, even when its
        # ambient punctured code is not even.
        pivot = next((w for w in current if weight(w) & 1), None)
        if pivot is not None:
            current.remove(pivot)
            current = [w ^ pivot if weight(w) & 1 else w for w in current]
        words = span(current)
        for basis in rref_subspaces(len(current), h):
            if direct_pairing([words[i] for i in basis], length):
                return True
    return False


def exceptional(columns, k, m, d, h, puncturing, spectrum, checked):
    n = len(columns)
    t = (d + 1) // 2
    require(m >= 2 and 1 <= d <= 2 * m and n == 2 * m + int(puncturing),
            "Exceptional-case domain")
    require(k == h + 2 and 0 not in columns, "Expected full-support parent")
    rows = rows_from_columns(columns, k)
    require(Counter(weight(w) for w in timed(span(rows))) == spectrum,
            "Parent weight enumerator does not match the classification")

    # A simplex minus an (h-2)-flat, padded with one zero coordinate.
    half = list(range(1 << (h - 2), 1 << h)) + [0]
    require(len(half) == m and
            min(weight(x) for x in timed(span(rows_from_columns(half, h))[1:])) >= t,
            "Half-code existence check failed")
    next_length = {(6, 12): 26, (7, 24): 50}[(h + 1, t)]
    require(next_length > m, "Half dimension not certified")

    # Uniqueness of the full-support parent also excludes dimension k+1:
    # in such a code, the kernel of an active coordinate would contain a
    # k-subcode with a zero column. For (49,47), first extend any putative
    # length-98 code by overall parity, raising odd distance 47 to 48.
    # Conversely every puncture of the parent has distance at least 47.
    tested, good = plane_search(columns, k, puncturing)
    independently_possible = direct_verifier(rows, n, h, d, puncturing)
    require(independently_possible == bool(good),
            "Message-kernel and direct subcode searches disagree")
    scope = "all punctures of the unique parent" if puncturing else "the unique ambient class"
    checked.append(f"(m,d)=({m},{d}): {scope}, all {tested} planes, "
                   f"{good} admit a pairing, ambient optimum {k}, half optimum {h}")
    if good:
        return None

    # Adding (1^m,0^m) to any doubled optimal half-code gives dimension
    # h+1: every word of the new coset has weight m. The exclusion of k
    # above therefore determines the constrained optimum as well.
    require(m >= d, "One-dimensional extension bound inapplicable")
    return {
        "m": m, "d": d, "ambient_optimum": k, "half_optimum": h,
        "diagonal_constrained_optimum": h + 1,
        "parent_generator_columns_low_bit_is_row_0": columns,
        "ambient_construction": "delete column 0 (zero-based index)" if puncturing
                                else "row space of the parent generator",
        "classification": "Kurz Lemma 27; parity extension"
                          if puncturing else "unique [50,7,24] class cited after Kurz Lemma 20",
        "half_generator_columns_low_bit_is_row_0": half,
        "admissible_kernel_planes": good,
    }


def main():
    checked = []
    last_k = 11
    status, witness = "none_found", None
    note = "No counterexample occurs among the completed parameter pairs."
    try:
        for k in timed(range(12, 129)):
            flat_family(k)
            last_k = k
        witness = exceptional(parent99(), 8, 49, 47, 6, True,
                              {0: 1, 48: 210, 56: 36, 64: 9}, checked)
        if witness is None:
            witness = exceptional(parent50(), 7, 25, 24, 5, False,
                                  {0: 1, 24: 108, 32: 19}, checked)
        if witness is not None:
            status = "counterexample"
            note = "No largest ambient code attains the diagonal equality, and the constrained optimum is one dimension smaller."
    except Deadline:
        note = "The deadline stopped the search; only completed cases are listed."
    except (ArithmeticError, ValueError, KeyError) as exc:
        status, witness = "error", None
        note = f"An exact certificate check failed: {exc}."
    if last_k >= 12:
        checked.insert(0, f"k=12..{last_k} inclusive, m=2^(k-1)-27, d=m-1: "
                       "simplex minus disjoint flats of dimensions 4,5,3, "
                       "all four intersection dimensions e=0..3; "
                       "good kernel plane counts 0,1,3,7 respectively")
    print(json.dumps({"status": status, "checked": "; ".join(checked) or "No completed cases",
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
