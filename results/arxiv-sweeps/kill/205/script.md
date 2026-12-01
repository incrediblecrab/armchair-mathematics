```python
import time

DEADLINE = time.monotonic() + 870  # Leave time to emit the result.
import sys
sys.dont_write_bytecode = True

import json
from math import gcd


LIMIT = 12


class TimeUp(Exception):
    pass


class CertificateError(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def lcm(a, b):
    return a // gcd(a, b) * b


def cases():
    # Cheapest first by number of summands, hence also by number of
    # ordered summand pairs. Break ties lexicographically without sorting.
    for cost in range(1, (LIMIT - 1) ** 3 + 1):
        tick()
        for p in range(2, LIMIT + 1):
            tick()
            for q in range(p, LIMIT + 1):
                tick()
                r_minus_one, rem = divmod(cost, (p - 1) * (q - 1))
                r = r_minus_one + 1
                if rem == 0 and q <= r <= LIMIT:
                    yield p, q, r


def summands(P, w):
    # Yield (internal shift, suspension) of M = Omega^2 k, an MCM module.
    for i in range(P[0] - 1):
        tick()
        for j in range(P[1] - 1):
            tick()
            for k in range(P[2] - 1):
                tick()
                yield -(i * w[0] + j * w[1] + k * w[2]), i + j + k


def tate_test(P, w, D):
    # Strict reading: only triangulated suspensions are free in generation;
    # Hom is degree zero for the specified Z-grading, for EVERY suspension
    # n in Z. In particular we do not impose separate variable gradings.
    #
    # In the graded singularity category, M[2] = k. Compute the Homs of k
    # by its complete Tate resolution. Its free generators are (I,t), I a
    # subset of the three variables, t any integer, of homological degree
    # |I|+2t and internal degree w(I)+tD. Indeed the ordinary hypersurface
    # Tate resolution is Koszul with a divided-power generator of bidegree
    # (2,D); extending its periodic tail in both directions gives this
    # complete resolution. All differentials vanish after applying Hom(-,k).
    #
    # For index difference d=v-u the target twist is -dot(d,w). Thus each
    # subset determines at most one t, with no truncation in either direction.
    dim_zero = 0
    for x in range(2 - P[0], P[0] - 1):
        tick()
        for y in range(2 - P[1], P[1] - 1):
            tick()
            for z in range(2 - P[2], P[2] - 1):
                tick()
                for mask in range(8):
                    i, j, k = mask & 1, (mask >> 1) & 1, mask >> 2
                    t, rem = divmod(
                        (x - i) * w[0] + (y - j) * w[1] + (z - k) * w[2], D
                    )
                    if rem:
                        continue
                    if i + j + k + 2 * t != x + y + z:
                        return None
                    dim_zero += (
                        (P[0] - 1 - abs(x))
                        * (P[1] - 1 - abs(y))
                        * (P[2] - 1 - abs(z))
                    )
    # This box generates: the perfect-module filtrations in verify_generation
    # extend each index interval by its missing endpoint. The resulting full
    # box hits every residue mod D since P_i*w_i=D and gcd(w)=1.
    return dim_zero


# Independent Hom verification, using polynomial maps modulo homotopies,
# not the Tate generator formula. The factorization for one variable is
# A = [[0,x],[x^(p-1),0]]. Their signed tensor product factors f. Unfolded,
# its differential is contraction by the variables plus exterior product
# by (x_i^(P_i-1)). Its map from homological degree 3 to 2 presents M:
# it is precisely that map in the ordinary free resolution of k.
# By the graded hypersurface correspondence, closed factorization maps
# modulo homotopies compute MCM maps modulo graded projectives.
#
# Use doubled internal charges: x has charge 2w and the two basis vectors
# have charges 0 and 2w-D, so A is odd of charge D. In unfolded degree m
# a basis vector of charge h has internal degree (h+mD)/2. Consequently a
# map to twist s and suspension n has parity n mod 2 and charge 2s+nD.

def monomial_maps(w, D, parity, charge):
    basis_charges = (0, 2 * w - D)
    result = []
    for col in (0, 1):
        row = col ^ parity
        e, rem = divmod(charge + basis_charges[col] - basis_charges[row], 2 * w)
        if rem == 0 and e >= 0:
            result.append((row, col, e))
    return result


def differential_rank(p, w, D, parity, charge):
    # Matrix of B -> A B - (-1)^parity B A in monomial bases.
    src = monomial_maps(w, D, parity, charge)
    dst = monomial_maps(w, D, 1 - parity, charge + D)
    mat = [[0] * len(src) for _ in dst]
    powers = (p - 1, 1)  # A sends column c to row 1-c.
    for j, (r, c, e) in enumerate(src):
        mat[dst.index((1 - r, c, e + powers[r]))][j] += 1
        mat[dst.index((r, 1 - c, e + powers[1 - c]))][j] += 1 if parity else -1
    if len(src) == len(dst) == 2:
        if mat[0][0] * mat[1][1] != mat[0][1] * mat[1][0]:
            return 2
    return int(any(any(row) for row in mat))


def local_cohomology(p, w, D):
    # Below -bound there are no maps. Above bound every entry is divisible
    # by x. If xB is closed then B is closed (over C[x]); xB is a boundary
    # since A E + E A = x*identity for the matrix unit E in row 1, column 0.
    # This proves the cutoff on the actual polynomial complex.
    bound = abs(2 * w - D)
    support = []
    for charge in range(-bound, bound + 1):
        tick()
        for parity in (0, 1):
            dim = (
                len(monomial_maps(w, D, parity, charge))
                - differential_rank(p, w, D, parity, charge)
                - differential_rank(p, w, D, 1 - parity, charge - D)
            )
            require(dim >= 0, "negative kernel-modulo-image dimension")
            if dim:
                support.append((charge, parity, dim))
    return support


def verify_homs(P, w, D):
    # End of the signed tensor product is the tensor product of the three
    # polynomial End complexes, with the commutator differential. Kunneth
    # over C gives their tensor cohomology. Combine ALL classes of matching
    # TOTAL charge and parity, even when their individual charges differ.
    groups = [local_cohomology(P[i], w[i], D) for i in range(3)]
    dim_zero = 0
    for a, i, da in groups[0]:
        tick()
        for b, j, db in groups[1]:
            tick()
            for c, k, dc in groups[2]:
                tick()
                for su, hu in summands(P, w):
                    tick()
                    for sv, hv in summands(P, w):
                        tick()
                        n, rem = divmod(a + b + c - 2 * (sv - su), D)
                        if rem or n % 2 != (i ^ j ^ k):
                            continue
                        require(n == hv - hu, "nonzero Hom in a nonzero suspension")
                        dim_zero += da * db * dc
    return dim_zero


def verify_generation(P, w, D):
    # Work in the graded singularity category (equivalent to stable graded
    # MCM for Gorenstein R). From each summand we obtain k(s) by suspension.
    # [2]=(D) for graded factorizations, so marking a residue certifies all
    # twists in THAT residue, not arbitrary internal shifts.
    known = bytearray(D)
    for s, _ in summands(P, w):
        tick()
        known[s % D] = 1

    # B_i = R/(the two other variables) = C[x_i]/x_i^P_i is perfect:
    # the other variables form a system of parameters in the CM ring R,
    # hence a regular sequence. Its power filtration has factors
    # k(t-j*w_i), 0<=j<P_i, after twisting by t. If all but the bottom
    # factor are known, the quotient by that factor is built by extensions.
    # The short exact sequence with perfect middle term then gives the
    # bottom factor. Try only this explicit cone rule.
    missing = D - sum(known)
    while missing:
        tick()
        before = missing
        for s in range(D):
            tick()
            if known[s]:
                continue
            for i in range(3):
                tick()
                for j in range(1, P[i]):
                    tick()
                    if not known[(s + j * w[i]) % D]:
                        break
                else:
                    known[s] = 1
                    missing -= 1
                    break
        require(missing < before, "cone closure did not reach all twists of k")

    # Why all k(s) suffice: on ANY graded factorization F, differentiating
    # its differential squared = f gives a homogeneous null-homotopy of
    # multiplication by each partial derivative. Take successive cones of
    # these multiplications, i.e. tensor with their Koszul complex. Each
    # cone splits in the singularity category, so the final object contains
    # F as a summand. In the derived module description this Koszul tensor
    # has finite-length cohomology: all three pure powers x_i^(P_i-1)
    # annihilate its cohomology. Its truncations and graded composition
    # series therefore build it from k(s). This proves thick generation.


def certify(P, w, D, a, predicted_dim):
    require(2 <= P[0] <= P[1] <= P[2] <= LIMIT, "invalid exponent triple")
    require(min(w) > 0 and max(w) > 1, "not in the nonstandard search range")
    require(all(p * v == D for p, v in zip(P, w)), "inhomogeneous relation")
    require(gcd(gcd(w[0], w[1]), w[2]) == 1, "nonprimitive grading")
    # These checks also pin down D as the least common multiple. Over C
    # this positive polynomial grading gives R_0=C. The nonzero single
    # relation gives a dimension-two Gorenstein hypersurface. Its partials
    # P_i*x_i^(P_i-1) vanish together only at R_+, proving regularity even
    # at all nonhomogeneous primes away from the vertex. Graded adjunction
    # gives omega_R=R(D-sum(w)) for the twist convention in the question.
    require(a == D - sum(w) and a >= 0, "canonical shift does not refute negativity")
    dim = verify_homs(P, w, D)
    require(dim == predicted_dim and dim > 0, "independent End dimensions disagree")
    verify_generation(P, w, D)
    return {
        "field": "C",
        "variables": ["x", "y", "z"],
        "relation": f"x^{P[0]} + y^{P[1]} + z^{P[2]}",
        "weights": w,
        "relation_degree": D,
        "a": a,
        "T": {
            "M": "kernel of (x,y,z): direct sum_i R(-w_i) -> R",
            "index_box": [[0, p - 2] for p in P],
            "construction": "For every integer u in the inclusive box, take one "
                            "M(-sum_i u_i*w_i)[sum_i u_i] and form their direct sum.",
        },
        "stable_End_dimension": dim,
    }


def main():
    count, last, witness = 0, None, None
    status = "none_found"
    note = "No tested box refuted negativity; other tilting candidates are not excluded."
    try:
        for P in cases():
            tick()
            D = lcm(lcm(P[0], P[1]), P[2])
            w = tuple(D // p for p in P)
            a = D - sum(w)
            # All variables survive modulo R_+^2, so max(w)>1 is exactly
            # non-generation in degree one for this family.
            if a < 0 or max(w) == 1:
                continue
            dim = tate_test(P, w, D)
            if dim is not None:
                witness = certify(P, w, D, a, dim)
            count += 1
            last = P
            if witness is not None:
                status = "counterexample"
                note = "Polynomial maps modulo homotopy verify rigidity in every suspension, and the cone closure verifies generation."
                break
    except TimeUp:
        note = "The wall-time cutoff was reached; only fully checked cases are counted."
    except (CertificateError, ArithmeticError, LookupError, ValueError, MemoryError) as exc:
        status, witness = "error", None
        note = f"The computation failed with {type(exc).__name__}: {exc}."

    checked = (
        f"First {count} eligible triples (last: {last}) in increasing "
        "((p-1)(q-1)(r-1),p,q,r) order, for 2<=p<=q<=r<=12, "
        "D=lcm(p,q,r), w=(D/p,D/q,D/r), D-sum(w)>=0 and max(w)>1; "
        "tested the box of Omega^2(k)(-dot(u,w))[sum(u)] "
        "for 0<=u_i<=(p,q,r)_i-2 as one direct sum per triple."
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
