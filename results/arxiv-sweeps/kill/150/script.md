```python
import time

START = time.monotonic()
SEARCH_END = START + 855
VERIFY_END = START + 885

import json
from math import isqrt

BOX = 200
MAX_A = 4096  # Finish the suggested range through 256 first, then continue.


class Deadline(Exception):
    pass


def check(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def norm(a, b):
    return a * a + a * b + 3 * b * b


def ball(limit):
    # 4*N(a,b) = (2*a+b)^2 + 11*b^2.
    bound = isqrt(4 * limit // 11)
    for b in range(-bound, bound + 1):
        check()
        s = isqrt(4 * limit - 11 * b * b)
        for a in range(-((s + b) // 2), (s - b) // 2 + 1):
            check()
            yield a, b


def prime_grid(X, Y):
    """One 16-bit digit per lattice point, 1 exactly for prime elements."""
    width = 2 * X + 1
    raw = bytearray(b"\x01\x00") * (width * (2 * Y + 1))
    origin = Y * width + X
    for a in (-1, 0, 1):  # Zero and the only units.
        raw[2 * (origin + a)] = 0

    # O is norm-Euclidean: round the imaginary coordinate to a lattice
    # row, then the real coordinate on that row. The squared error is
    # at most 11/16 + 1/4 < 1. Thus irreducible elements are prime.
    # Strike actual products in O, not elements of composite rational norm:
    # in particular an inert rational prime must survive this sieve.
    M = norm(X, Y)  # Maximum norm anywhere in the rectangle.
    for a, b in ball(isqrt(M)):
        check()
        if b < 0 or (b == 0 and a <= 1):
            continue  # One sign of each possible smaller nonunit factor.
        for c, d in ball(M // norm(a, b)):
            check()
            if d == 0 and -1 <= c <= 1:
                continue
            x = a * c - 3 * b * d
            y = b * c + (a + b) * d
            if -X <= x <= X and -Y <= y <= Y:
                raw[2 * ((y + Y) * width + x + X)] = 0
    return int.from_bytes(raw, "little")


def sweep():
    # 12*N(u,v) = (u+6*v)^2 + 11*u^2; ball() gives the other bound.
    U = isqrt(12 * MAX_A // 11)
    V = isqrt(4 * MAX_A // 11)
    if (2 * U + 1) * (2 * V + 1) >= 0x8000:
        raise ValueError("the disc bound exceeds the packed counter capacity")
    X, Y = BOX + U, BOX + V
    width = 2 * X + 1
    primes = prime_grid(X, Y)

    shifts = {}
    for u, v in ball(MAX_A):
        check()
        shifts.setdefault(norm(u, v), []).append(16 * (v * width + u))

    # Put a 1 in the low bit of each centre's digit. The padding ensures
    # that shifting a prime flag to any inspected centre never wraps a row.
    row = ((1 << (16 * (2 * BOX + 1))) - 1) // 0xffff
    ones = 0
    for b in range(-BOX, BOX + 1):
        check()
        ones |= row << (16 * ((Y + b) * width + X - BOX))
    high_bits = ones << 15
    origin_shift = 16 * (Y * width + X)

    # Strict reading: closed discs at integral centres, no admissibility
    # condition, and distinct lattice points even when they are associates.
    # Integer norms make every real A equivalent to floor(A). Below 3
    # the origin disc contains only zero and units, so is ineligible.
    counts = 0
    for k in range(MAX_A + 1):
        check()
        for shift in shifts.get(k, ()):
            check()
            if shift >= 0:
                counts += primes >> shift
            else:
                counts += primes << (-shift)
        if k < 3:
            continue

        n0 = (counts >> origin_shift) & 0xffff
        # Each digit is < 2^15, so neither the sums nor this comparison
        # carry between digits. A selected high bit means count > n0.
        hits = ((counts + ones * (0x7fff - n0)) & high_bits) if n0 else 0
        if hits:
            idx = (hits.bit_length() - 1) // 16
            iy, ix = divmod(idx, width)
            nx = (counts >> (16 * idx)) & 0xffff
            yield k, (ix - X, iy - Y, nx, n0)
            return
        yield k, None


def rational_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        check(VERIFY_END)
        if n % d == 0:
            return False
    return True


def quotient_is_field(a, b):
    # Independent prime-ideal test. For nonzero z, multiplication by z
    # has determinant n, so O/(z) has n elements. A finite domain is a
    # field. Its additive group has at most two generators here, so its
    # size can only be p or p^2 for a rational prime p.
    n = a * (a + b) + 3 * b * b
    if n < 2:
        return False
    if rational_prime(n):
        return True  # A unital ring of prime order is a field.
    p = isqrt(n)
    if p * p != n or not rational_prime(p):
        return False

    # A field of order p^2 has characteristic p, forcing (p) = (z)
    # by equal index. Equality is equivalent here to p dividing both
    # coefficients. Then test F_p[T]/(T^2-T+3) for being a field.
    if a % p or b % p:
        return False
    for r in range(p):
        check(VERIFY_END)
        if (r * r - r + 3) % p == 0:
            return False
    return True


def direct_count(a, b, k):
    # Independent square enumeration: 2*N(u,v) >= u^2 + v^2.
    radius = isqrt(2 * k)
    total = 0
    for y in range(b - radius, b + radius + 1):
        check(VERIFY_END)
        v = y - b
        for x in range(a - radius, a + radius + 1):
            check(VERIFY_END)
            u = x - a
            if (2 * u + v) ** 2 + 11 * v * v <= 4 * k:
                total += quotient_is_field(x, y)
    return total


def main():
    last = 2
    verifying = False
    status, witness = "none_found", None
    note = "No eligible translated disc in the checked range beat the origin."
    try:
        for k, hit in sweep():
            last = k  # The packed comparison covered the entire box at k.
            if hit is None:
                check()
                continue
            verifying = True
            check(VERIFY_END)
            a, b, nx, n0 = hit
            if not (-BOX <= a <= BOX and -BOX <= b <= BOX and 3 <= k <= MAX_A):
                raise ArithmeticError("decoded candidate outside the search range")
            vx = direct_count(a, b, k)
            v0 = direct_count(0, 0, k)
            if (vx, v0) != (nx, n0) or not vx > v0 > 0:
                raise ArithmeticError("independent disc counts did not confirm the candidate")
            witness = {"A": k, "xi": {"a": a, "b": b}, "pi_xi": vx, "pi_0": v0}
            status = "counterexample"
            note = "Independent closed-disc enumeration and prime-ideal tests confirmed the inequality violation."
            break
    except Deadline:
        if verifying:
            status = "error"
            note = "Independent verification timed out, so no witness is reported."
        else:
            note = "The search reached its time limit without a violation in the completed range."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation failed ({type(exc).__name__}: {exc})."

    checked = (
        f"Every xi=a+b*alpha with integer |a|,|b| <= {BOX} and every real "
        f"A with 3 <= floor(A) <= {last}."
        if last >= 3 else "No eligible threshold comparison completed."
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
