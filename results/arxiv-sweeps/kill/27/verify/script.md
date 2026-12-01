```python
"""Run as: python3 checker.py < witness.json"""
import json
import sys
from array import array
from itertools import compress
from math import gcd, isqrt, prod

IDENTITY = (1, 0, 0, 1)


class InvalidWitness(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidWitness(reason)


def lcm(a, b):
    return a // gcd(a, b) * b


def trial_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    return array("L", compress(range(limit + 1), sieve))


def prime_divisors(n, primes):
    factors = set()
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            factors.add(p)
            while n % p == 0:
                n //= p
    if n > 1:
        factors.add(n)
    return factors


def multiply(A, B, q):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % q, (a * f + b * h) % q,
            (c * e + d * g) % q, (c * f + d * h) % q)


def power(A, k, q):
    result = IDENTITY
    while k:
        if k & 1:
            result = multiply(result, A, q)
        A = multiply(A, A, q)
        k >>= 1
    return result


def least_period(bound, factors, returns):
    # The return times are exactly the multiples of the least period.
    if not returns(bound):
        raise ArithmeticError("The independently derived period bound failed.")
    for p in factors:
        while bound % p == 0 and returns(bound // p):
            bound //= p
    return bound


def check(w):
    generators = w["generators"]
    require(w["points"] == "Tuples of affine lines, one in each listed F_q^2, "
            "whose directions are M_q^j span((1,0)) for a common "
            "0<=j<direction_period; all offsets are independent."
            and generators["h"] == "Apply the listed matrix to each plane simultaneously."
            and w["translation_action"] ==
            "Translate only the indicated plane; maps act on lines by image.",
            "The point or generator definition is not the stated action.")

    matrices = {}
    for plane in w["planes"]:
        q, A = plane["prime"], plane["row_major_matrix"]
        require(type(q) is int and q > 1 and q not in matrices,
                "The plane labels must be distinct integers greater than one.")
        require(isinstance(A, list) and len(A) == 4 and all(type(x) is int for x in A),
                "A plane does not specify a two-by-two integer matrix.")
        matrices[q] = tuple(x % q for x in A)
    require(matrices, "With no planes there cannot be more than one point.")

    primes = trial_primes(isqrt(max(matrices) + 1))
    orders, periods = {}, {}
    group_primes = set(matrices)
    L = B = 1
    for q, A in matrices.items():
        require(prime_divisors(q, primes) == {q}, f"The field label {q} is composite.")
        a, b, c, d = A
        require((a * d - b * c) % q != 0, f"The matrix in the {q}-plane is singular.")

        # |GL(2,q)| counts choices of two independent columns.
        factors = {q} | prime_divisors(q - 1, primes) | prime_divisors(q + 1, primes)
        m = least_period((q*q - 1) * (q*q - q), factors,
                         lambda k: power(A, k, q) == IDENTITY)
        t = least_period(m, factors, lambda k: power(A, k, q)[2] == 0)
        orders[q], periods[q] = m, t
        L, B = lcm(L, m), lcm(B, t)
        group_primes.update(p for p in factors if m % p == 0)

    bound = w["direction_period"]
    require(type(bound) is int and bound >= B,
            "The stated range of directions is not a nonempty orbit closed under h.")
    degree = B * prod(matrices.keys())
    require(type(w["degree"]) is int and degree == w["degree"] and degree > 1,
            "The number of distinct line tuples is not the declared degree greater than one.")

    # In each plane the available translations span all M^i v for listed v.
    # By Cayley-Hamilton, v and Mv suffice, including for negative powers.
    # The through-origin tuple reaches every offset at j=0 iff each span
    # projects onto F_q^2/span(e1); h then reaches every other direction tuple.
    movable = set()
    for row in generators["translations_q_dx_dy"]:
        require(isinstance(row, list) and len(row) == 3 and all(type(x) is int for x in row),
                "A translation is not an integer triple.")
        q, x, y = row
        require(q in matrices, "A translation names a nonexistent plane.")
        _, _, c, d = matrices[q]
        if y % q or (c*x + d*y) % q:
            movable.add(q)
    require(movable == set(matrices),
            "The orbit of the through-origin tuple misses some offsets in its initial directions.")

    for q, t in periods.items():
        if t < q + 1:
            # A full translation span contains a missed direction; a rank-one
            # span is invariant and, by movability, is not in the orbit of e1.
            return False, (f"A translation of order {q} fixes no tuple because its direction "
                           f"is outside the orbit of {t} directions in the {q}-plane.")

    # Every local direction occurs, so no proper nonzero translation span is
    # invariant: the generated group contains all independent translations.
    # Its affine action is faithful: every local line occurs in a tuple, and
    # intersections of lines determine affine points. Thus L is also ord(h)
    # as a permutation, and each element has a well-defined linear part h^k.
    families = {}
    for p in sorted(group_primes):
        for d in (1, p, p*p):
            if L % d or (d == 1 and p not in matrices):
                continue
            k = 0 if d == 1 else L // d
            projection_order = L // gcd(L, k)

            # Every unit multiple of k generates the same cyclic subgroup:
            # it has the same direction returns and local identity tests.
            fixed = 0
            if k % B == 0:
                # M^k preserves e1 and commutes with M, hence acts by the
                # same scalar on e1 and Me1, which are independent.
                # A nonidentity scalar fixes just the zero offset.
                fixed = B * prod(q for q, m in orders.items() if k % m == 0)
            if d != 1:
                families[p, d, None] = projection_order, fixed

            if p in matrices:
                # M^(p+1) is scalar by the same basis argument, so its
                # matrix order divides (p+1)(p-1) and has no p-part.
                if k % orders[p] != 0:
                    raise ArithmeticError("A p-power projection acts nontrivially in its p-plane.")
                # A nonzero translation fixes all offsets precisely when
                # its direction matches; exactly B/(p+1) common indices match.
                families[p, d, p] = lcm(projection_order, p), fixed // periods[p]

    # Exhaustiveness: for an element of order p or p^2 the projection order
    # divides that order. In each q != p plane, averaging the affine orbit
    # of zero over all powers gives a fixed affine point (p is invertible).
    # Independent translations conjugate those components to linear maps.
    # Only the single p-plane can retain a translation, and every nonzero
    # vector there gives the count above, without assuming vector conjugacy.
    deranger = next(((p, d, q, r) for (p, d, q), (r, f) in families.items()
                     if r in (p, p*p) and f == 0), None)

    # Audit the search annotations separately: they do not decide whether
    # the reconstructed permutation group is a counterexample.
    notes = []
    if bound != B:
        notes.append("the reported direction period is not minimal")
    if w["multiplier_order"] != L:
        notes.append("the reported multiplier order is incorrect")

    columns = ["p", "projection_order_d", "translated_plane_or_null",
               "permutation_order", "fixed_point_count"]
    convention = ("For d=1 take h^0; otherwise take h^(u*multiplier_order/d) for EVERY "
                  "1<=u<d coprime to d, and after that power translate by (1,0) on "
                  "the indicated plane if non-null.")
    if w["class_columns"] != columns or w["representatives"] != convention:
        notes.append("the table does not use the stated representative convention")
    else:
        seen = set()
        bad = False
        for row in w["inspected_class_families"]:
            if (not isinstance(row, list) or len(row) != 5
                    or any(type(row[i]) is not int for i in (0, 1, 3, 4))
                    or not (row[2] is None or type(row[2]) is int)):
                bad = True
                continue
            key = tuple(row[:3])
            if key in seen or families.get(key) != tuple(row[3:]):
                bad = True
            seen.add(key)
        if bad:
            notes.append("the reported class table differs from the reconstruction")
        # A fixed-point-free p-element has cycle lengths divisible by p.
        if any(degree % key[0] == 0 and key not in seen for key in families):
            notes.append("the search omitted a relevant family")

    if deranger is None:
        reason = "The action is transitive and every element of prime or prime-square order fixes a line tuple"
    else:
        _, d, q, r = deranger
        element = f"h^(ord(h)/{d})"
        if q is not None:
            element += f" followed by translation by (1,0) in the {q}-plane"
        reason = f"The element {element} has order {r} and fixes no line tuple"
    if notes:
        reason += "; " + "; ".join(notes)
    return deranger is None, reason + "."


if __name__ == "__main__":
    try:
        refutes, reason = check(json.load(sys.stdin))
    except InvalidWitness as exc:
        refutes, reason = False, str(exc)
    except json.JSONDecodeError:
        refutes, reason = False, "The input is not a JSON witness."
    except KeyError as exc:
        refutes, reason = False, f"The witness is missing the required field {exc}."
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
