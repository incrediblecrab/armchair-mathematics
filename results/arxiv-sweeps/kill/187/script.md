```python
import time

DEADLINE = time.monotonic() + 840  # Reserve a minute for clean termination.

import json
from itertools import combinations_with_replacement, product


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def subgroups():
    # No computational cutoff was reported. Search all 16 subgroups of
    # the proposed shear group, in increasing order of group size.
    yield ()
    for t in range(1, 8):
        yield (t,)
    for normal in range(1, 8):
        poll()
        plane = (t for t in range(1, 8) if bin(t & normal).count("1") % 2 == 0)
        yield (next(plane), next(plane))  # Distinct nonzero binary vectors.
    yield (1, 2, 4)


def elements(basis):
    for mask in range(1 << len(basis)):
        poll()
        t = 0
        for j, v in enumerate(basis):
            if mask & (1 << j):
                t ^= v
        yield t


def entries(t):
    # M = [[p,q],[q,r]].
    return t & 1, (t >> 1) & 1, (t >> 2) & 1


def binary_rank(columns):
    pivots = {}  # At most ten columns in any call.
    for v in columns:
        poll()
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def stabilizers_ok(basis):
    # Strict reading: all v over the algebraic closure, not just finite-field
    # points. The a coordinates are irrelevant. Every row of M tests one of
    # 0, b1, b2, b1+b2. Their vanishing patterns are exhausted below.
    # Encode 1 and omega by 1 and 2 in F4; only addition (XOR) is needed.
    for b1, b2 in ((0, 0), (1, 0), (0, 1), (1, 1), (1, 2)):
        poll()
        size = 0
        reflections = []
        for t in elements(basis):
            p, q, r = entries(t)
            if (p * b1) ^ (q * b2) or (q * b1) ^ (r * b2):
                continue
            size += 1
            if t and (p * r == q):  # Nonzero and determinant zero: rank exactly one.
                reflections.append(t)
        # Composition adds matrices; the empty set generates the trivial group.
        if size != 1 << binary_rank(reflections):
            return False
    return True


def fixed_dimension(basis, degree):
    mons = tuple(combinations_with_replacement(range(4), degree))
    index = {m: i for i, m in enumerate(mons)}

    def column(m):
        constraints = 0
        for t in elements(basis):
            p, q, r = entries(t)
            # Pullback uses the inverse, which equals this shear in characteristic 2.
            forms = ((0,) + (2,) * p + (3,) * q,
                     (1,) + (2,) * q + (3,) * r, (2,), (3,))
            delta = 1 << index[m]
            for term in product(*(forms[i] for i in m)):  # Streams at most 9 terms.
                delta ^= 1 << index[tuple(sorted(term))]
            constraints |= delta << (t * len(mons))
        return constraints

    # These binary linear equations have the same rank over the algebraic closure.
    return len(mons) - binary_rank(column(m) for m in mons)


def make_witness(basis):
    matrices = []
    for t in basis:
        p, q, r = entries(t)
        matrices.append([[p, q], [q, r]])
    return {
        "field": "algebraic closure of F_2",
        "coordinates": ["a1", "a2", "b1", "b2"],
        "action": "(a,b) -> (a+M*b,b) for M in the F_2-span of M_basis",
        "M_basis": matrices,
    }


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def verify(witness):
    # Independent verifier: rebuild from the output matrices, not search codes.
    # Prove non-polynomiality directly by exhibiting five cotangent classes.
    basis = witness["M_basis"]
    require(len(basis) <= 3 and all(
        len(m) == 2 and all(len(row) == 2 and all(c in (0, 1) for c in row)
                            for row in m) for m in basis), "invalid binary shear basis")
    order = 1 << len(basis)

    def matrix(label):
        return tuple(sum(m[i][j] for h, m in enumerate(basis) if label & (1 << h)) % 2
                     for i in range(2) for j in range(2))

    # These maps compose by binary addition and are their own inverses.
    normals = {}
    for s in range(1, order):
        poll()
        p, q, r, u = matrix(s)
        require(any((p, q, r, u)), "dependent group labels")
        require(q == r, "matrix outside the search family")
        if p * u == q * r:
            normal = (p, q) if p or q else (r, u)
            require(normal not in normals, "repeated singular kernel")
            normals[normal] = s

    # Distinct nonzero binary normals in dimension two are nonproportional
    # even over k. Thus for b != 0 at most one nonidentity map fixes b, and
    # that map has rank(g-I)=1. At b=0 check that the reflection labels span:
    # no nonzero binary linear functional may annihilate all of them.
    for h in range(1, order):
        poll()
        require(any(bin(h & s).count("1") % 2 for s in normals.values()),
                "reflections do not generate the stabilizer at zero")

    # A polynomial is a set of monomials with coefficient 1; each monomial
    # is a sorted tuple of coordinate indices. Degrees never exceed four.
    x, y, z, w = ({(i,)} for i in range(4))

    def multiply(f, g):
        out = set()
        for a in f:
            poll()
            for b in g:
                out ^= {tuple(sorted(a + b))}
        return out

    def fixed(f):
        for s in range(1, order):
            poll()
            p, q, r, u = matrix(s)
            images = (x ^ (z if p else set()) ^ (w if q else set()),
                      y ^ (z if r else set()) ^ (w if u else set()), z, w)
            out = set()
            for mon in f:
                poll()
                term = {()}
                for j in mon:
                    term = multiply(term, images[j])
                out ^= term
            if out != f:
                return False
        return True

    # Pure z,w terms are fixed and can be subtracted. Exhaust every nonzero
    # binary coefficient vector on the other monomials, one at a time.
    # A kernel over k would have a binary basis since the equations are binary.
    for d in (1, 2):
        mixed = [m for m in combinations_with_replacement(range(4), d) if m[0] < 2]
        for mask in range(1, 1 << len(mixed)):
            poll()
            f = {m for j, m in enumerate(mixed) if mask & (1 << j)}
            require(not fixed(f), "unexpected linear or quadratic invariant")

    cubic = {(0, 0, 2), (0, 2, 2), (1, 1, 3), (1, 3, 3)}
    require(fixed(z) and fixed(w) and fixed(cubic), "failed linear or cubic invariance")
    for j, variable in enumerate((x, y)):
        quartic = {()}
        for shift in (set(), z, w, z ^ w):
            quartic = multiply(quartic, variable ^ shift)
        require(fixed(quartic), "failed quartic invariance")
        require({m for m in quartic if all(i < 2 for i in m)} == {(j,) * 4},
                "failed quartic restriction")

    # Let m be the positive-degree invariant ideal. The cubic is not in m²:
    # degree 1 times degree 2 uses only z,w. Degree-four elements of m²
    # vanish at z=w=0 (splits 1+3 or 2+2), but the quartics restrict to
    # x^4,y^4. Together with z,w this gives five independent classes in m/m².
    # Strict reading: even an UNGRADED k-algebra isomorphism preserves this
    # dimension, which is four at every k-rational point of a polynomial 4-ring.


def main():
    done = 0
    witness = None
    status = "none_found"
    note = "No completed case supplied a counterexample."
    try:
        for basis in subgroups():
            poll()
            # If the ring were polynomial, homogeneous lifts of a basis of
            # m/m² would freely generate it (graded induction and trdeg four).
            # Their degree product is |G|: the ambient ring is finite of rank
            # |G| over the invariants by the fixed-field theorem, so compare
            # leading Hilbert-series terms. This works in modular characteristic.
            # Dimensions 2,3 therefore force degree product at least 1*1*3*3.
            if (stabilizers_ok(basis) and fixed_dimension(basis, 1) == 2
                    and fixed_dimension(basis, 2) == 3 and (1 << len(basis)) < 9):
                candidate = make_witness(basis)
                verify(candidate)
                witness = candidate
                status = "counterexample"
                note = ("Every stabilizer is generated by its rank-one elements, "
                        "but the invariant cotangent space at zero has dimension at least five.")
            done += 1
            if witness is not None:
                break
    except TimeoutError:
        note = "The wall-time budget expired before another case could be completed."
    except Exception as exc:
        status = "error"
        note = "Computation failed with {}: {}.".format(type(exc).__name__, str(exc).rstrip("."))

    checked = (
        "Completed the first {}/16 subgroup screens on (F2bar)^4 in this order: "
        "zero, lines <t> for t=1..7, planes t^perp for t=1..7, full binary "
        "3-space; bits 0,1,2 encode M11,M12=M21,M22 and perpendicular uses the "
        "binary dot product. Tested all stabilizer types until failure, then "
        "degree 1 for passes and degree 2 when the degree-1 dimension was 2."
    ).format(done)
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
