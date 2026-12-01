```python
import time

START = time.monotonic()

import json
from math import isqrt

CLASSES = (1, 121, 169, 289, 361, 529)
MAX_P = 2 * 10**8 - 1  # Continue in increasing order beyond Table 2's upper edge.
BLOCK = 840 * 128
SEARCH_END = START + 780
VERIFY_END = START + 880  # Reserve time for an independent full-cutoff scan.


class TimeLimit(Exception):
    pass


class VerificationError(Exception):
    pass


def check_time(deadline=SEARCH_END):
    if time.monotonic() >= deadline:
        raise TimeLimit


def admissible_primes():
    cap = isqrt(MAX_P)
    marked = bytearray(cap + 1)
    small_primes = []
    for q in range(2, cap + 1):
        check_time()
        if not marked[q]:
            small_primes.append(q)
            if q * q <= cap:
                marked[q*q::q] = b"\x01" * ((cap - q*q) // q + 1)

    for lo in range(0, MAX_P + 1, BLOCK):
        check_time()
        hi = min(lo + BLOCK - 1, MAX_P)
        composite = bytearray(hi - lo + 1)
        for q in small_primes:
            check_time()
            if q * q > hi:
                break
            first = max(q * q, ((lo + q - 1) // q) * q)
            if first <= hi:
                composite[first-lo::q] = b"\x01" * ((hi - first) // q + 1)

        for base in range(lo, hi + 1, 840):
            check_time()
            for residue in CLASSES:
                p = base + residue
                if 2 <= p <= hi and not composite[p - lo]:
                    yield p


def strict_hit(p, t):
    # Strict reading: use the unreduced modulus and least nonnegative
    # remainder; neither 0 nor 1 qualifies. The upper t cutoff is inclusive.
    m = 4 * t
    r = (-p) % m
    return 1 < r < m and (m + 1) % r == 0


def possible_remainders(p, k):
    # At a hit, k = ceil(p/(4t)), so 4kt = p+r. Writing 4t+1 = h*r
    # gives p+k = r*(k*h-1) = r*q. Thus r = -p mod 4k and q = -1 mod k.
    # At least one factor is <= isqrt(p+k); stream both possibilities.
    total = p + k
    bound = isqrt(total)
    step = 4 * k
    for r in range((-p) % step, bound + 1, step):
        check_time()
        if total % r == 0:  # The first r is nonzero since p is odd.
            yield r
    for q in range(max(1, k - 1), bound + 1, k):
        check_time()
        if total % q == 0:
            yield total // q


def find_hit(p):
    cutoff = (p - 1) // 2
    direct_end = cutoff if p <= 100_000 else min(cutoff, isqrt(p))
    for t in range(1, direct_end + 1):
        if (t & 255) == 0:
            check_time()
        if strict_hit(p, t):
            return t

    if direct_end < cutoff:
        # For every remaining t, ceil(p/(4t)) lies in [1, k_max].
        k_max = 1 + (p - 1) // (4 * (direct_end + 1))
        for k in range(1, k_max + 1):
            check_time()
            for r in possible_remainders(p, k):
                check_time()
                t, rem = divmod(p + r, 4 * k)
                if rem == 0 and direct_end < t <= cutoff and strict_hit(p, t):
                    return t
    return None


def verify_failure(p):
    # Independent of the sieve, factor-pair search, and strict_hit predicate.
    check_time(VERIFY_END)
    if p < 2 or divmod(p, 840)[1] not in CLASSES:
        raise VerificationError(f"Independent verification rejected p={p} as out of domain.")
    for d in range(2, isqrt(p) + 1):
        check_time(VERIFY_END)
        if p % d == 0:
            raise VerificationError(f"Independent verification found divisor {d} of {p}.")

    t = 1
    while 2 * t < p:
        if (t & 1023) == 0:
            check_time(VERIFY_END)
        m = 4 * t
        r = ((p + m - 1) // m) * m - p
        if 1 < r < m and ((m + 1) // r) * r == m + 1:
            raise VerificationError(f"Independent verification found a hit at p={p}, t={t}.")
        t += 1
    return t - 1


def main():
    count, through = 0, 1
    status, witness = "none_found", None
    note = "Every prime in the reported range has a strict Grid hit."
    verifying = None
    try:
        for p in admissible_primes():
            check_time()
            if find_hit(p) is None:
                verifying = p
                final_t = verify_failure(p)
                witness = {"p": p, "residue_mod_840": p % 840, "final_t": final_t}
                status = "counterexample"
                note = "Independent verification confirmed primality and found no strict Grid hit through the inclusive cutoff."
            count += 1
            through = p
            if witness is not None:
                break
        else:
            through = MAX_P
    except TimeLimit:
        if verifying is None:
            note = "The search time budget expired, and every prime in the completed prefix had a strict Grid hit."
        else:
            note = f"Independent verification timed out for p={verifying}, which is excluded from the reported prefix."
    except VerificationError as exc:
        status, note = "error", str(exc)

    classes = ",".join(map(str, CLASSES))
    checked = (f"All {count} primes p <= {through} with p mod 840 in {{{classes}}}, "
               "testing existence for integer 1 <= t <= (p-1)//2")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
