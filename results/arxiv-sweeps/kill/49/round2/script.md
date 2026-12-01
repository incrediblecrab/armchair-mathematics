```python
import time

START = time.monotonic()
SEARCH_END = START + 650
VERIFY_END = START + 880

import json
from fractions import Fraction
from math import gcd, isqrt, prod

LOW = 10008
HIGH = (1 << 22) - 1
MAX_OFFSET = 512
C = (7, 9, 11, 13)
DELTAS = (3, 1, -1, -3)


class Deadline(Exception):
    pass


def tick(end):
    if time.monotonic() >= end:
        raise Deadline()


def sieve():
    flags = bytearray(b"\x01") * (HIGH + 1)
    flags[:2] = b"\x00\x00"
    for d in range(2, isqrt(HIGH) + 1):
        tick(SEARCH_END)
        if flags[d]:
            start = d * d
            flags[start::d] = bytes((HIGH - start) // d + 1)
    return flags


def scaled_difference(p):
    """Return p^2 * (sum - 32*p^2) modulo p^7."""
    m = (p - 1) // 2
    mod = p**7

    # In the step to k, the four denominator factors are 10k +/- 1,3.
    # Their hits occur at 10k = t*p + delta, for t = 1,3,7,9 in
    # some order. Exactly two hits occur by m. Each has multiplicity
    # one: all factors are positive and < p^2 for 1 <= k < p.
    # After m, (1/2)_k^9 has valuation 9, so even after all four
    # denominator hits EVERY omitted term has valuation at least 5.
    a_num = den_unit = 1
    diff_num = 32 - 32 * p * p
    hits = 0
    for k in range(1, m + 1):
        if k & 511 == 0:
            tick(SEARCH_END)
        s = 100 * k * k
        d = 5 * k**5 * (s - 1) * (s - 9)
        n = -32 * (2 * k - 1)**9
        q = (((5532*k + 5464)*k + 2173)*k + 416)*k + 32

        # Common denominator D_k = d_1 ... d_k, never inverted at a pole.
        a_num = a_num * n % mod
        diff_num = (diff_num * d + q * a_num) % mod
        if d % p == 0:
            hits += 1
            d //= p
        den_unit = den_unit * d % mod

    if hits != 2 or den_unit % p == 0:
        raise ArithmeticError(f"Unexpected denominator valuation at p={p}")
    return diff_num * pow(den_unit, -1, mod) % mod


def literal_small(p):
    """Full rational sum, with no truncation or modular term recurrence."""
    half = power = Fraction(1)
    bottom = [Fraction(1) for _ in C]
    fact = 1
    total = Fraction(-32 * p**2)
    for k in range(p):
        tick(SEARCH_END)
        q = 5532*k**4 + 5464*k**3 + 2173*k**2 + 416*k + 32
        total += q * power * half**9 / (fact**5 * prod(bottom))
        power *= Fraction(-1024, 3125)
        half *= Fraction(2*k + 1, 2)
        fact *= k + 1
        for i, c in enumerate(C):
            bottom[i] *= Fraction(10*k + c, 10)
    scaled = total * p**2
    return scaled.numerator * pow(scaled.denominator, -1, p**7) % p**7


def independent_check(p):
    """Evaluate the defining products as units and valuations for all p terms."""
    if p <= 7:
        raise ValueError(f"Out-of-domain witness p={p}")
    for d in range(2, isqrt(p) + 1):
        tick(VERIFY_END)
        if p % d == 0:
            raise ValueError(f"Composite witness p={p}")

    mod = p**7
    z = -1024 * pow(3125, -1, mod) % mod
    inv2 = pow(2, -1, mod)
    inv10000 = pow(10**4, -1, mod)
    half = bottom = fact = power = 1
    vh = vb = 0
    result = -32 * p**4
    for k in range(p):
        if k & 127 == 0:
            tick(VERIFY_END)
        if k:
            j = k - 1
            x = 2*j + 1
            if x % p == 0:
                x //= p
                vh += 1
            half = half * x * inv2 % mod
            factors = 1
            for c in (7, 9, 11, 13):
                x = 10*j + c
                if x % p == 0:
                    x //= p
                    vb += 1
                factors *= x
            bottom = bottom * factors * inv10000 % mod
            fact = fact * k % mod
            power = power * z % mod

        e = 2 + 9*vh - vb
        if e < 0:
            raise ArithmeticError(f"Insufficient scaling at p={p}, k={k}")
        if e < 7:
            q = 32 + 416*k + 2173*k**2 + 5464*k**3 + 5532*k**4
            numerator = p**e * q * power * pow(half, 9, mod)
            denominator = pow(fact, 5, mod) * bottom % mod
            result = (result + numerator * pow(denominator, -1, mod)) % mod
    return result % mod


def block_numerators(delta):
    # At the first affected term b=(t*p+delta)/10, b reduces to
    # delta/10. Compute the weighted block from b to b+h divided
    # by a(b), at that specialization, over Q. A prime divisor of
    # its numerator makes the WHOLE local block cancel modulo p.
    # For p >= LOW and h <= MAX_OFFSET every ratio within this
    # block is a p-unit, and for t=1,3 the block ends before p/2.
    ratio_product = Fraction(1)
    block = Fraction(0)
    for h in range(MAX_OFFSET + 1):
        tick(SEARCH_END)
        y = delta + 10*h
        if h:
            ratio_product *= Fraction(
                -1024 * (y - 5)**9,
                3125 * y**5 * (y*y - 1) * (y*y - 9),
            )
        # 10^4 Q(y/10); the multiplier is a unit at every search prime.
        weight = (((5532*y + 54640)*y + 217300)*y + 416000)*y + 320000
        block += ratio_product * weight
        yield block.numerator


def primorial(primes):
    parts = []
    for i in range(0, len(primes), 128):
        tick(SEARCH_END)
        parts.append(prod(primes[i:i+128]))
    while len(parts) > 1:
        tick(SEARCH_END)
        merged = []
        for i in range(0, len(parts), 2):
            tick(SEARCH_END)
            merged.append(prod(parts[i:i+2]))
        parts = merged
    return parts[0] if parts else 1


def prime_hits(value, primes, product):
    # The gcd is squarefree and has no prime divisors outside this list.
    g = gcd(value, product)
    for i, p in enumerate(primes):
        if i & 511 == 0:
            tick(SEARCH_END)
        if g == 1:
            return
        if p*p > g:
            yield g
            return
        if g % p == 0:
            yield p
            g //= p


def candidates(flags):
    # Sample each unit class mod 40 at growing scales: this varies the
    # ordering of the four poles as well as the quadratic characters of
    # -1, 2 and 5, without assuming any character-dependent formula.
    for lower in [LOW] + [1 << e for e in range(14, 22)]:
        for r in range(1, 40, 2):
            tick(SEARCH_END)
            if gcd(r, 40) != 1:
                continue
            start = lower + (r - lower) % 40
            for p in range(start, min(2*lower, HIGH + 1), 40):
                tick(SEARCH_END)
                if flags[p]:
                    yield p
                    break

    classes = {r: [] for r in (1, 3, 7, 9)}
    for p in range(LOW | 1, HIGH + 1, 2):
        if p & 8191 == 1:
            tick(SEARCH_END)
        if flags[p]:
            classes[p % 10].append(p)
    products = {r: primorial(ps) for r, ps in classes.items()}
    blocks = {d: block_numerators(d) for d in DELTAS}
    for _ in range(MAX_OFFSET + 1):
        tick(SEARCH_END)
        for delta, stream in blocks.items():
            value = next(stream)
            if value == 0:  # Identical cancellation is not an exceptional prime.
                continue
            for t in (1, 3):
                r = -delta * pow(t, -1, 10) % 10
                yield from prime_hits(value, classes[r], products[r])


def main():
    checked = set()
    small = (11, 13, 17, 19)
    status = "none_found"
    witness = None
    note = "The finite construction search finished without a counterexample."
    pending = None
    try:
        from itertools import chain

        flags = sieve()
        for p in chain(small, candidates(flags)):
            tick(SEARCH_END)
            if p in checked:
                continue
            if not (7 < p <= HIGH and flags[p]):
                raise ValueError(f"Invalid candidate p={p}")
            residue = scaled_difference(p)
            if p in small and residue != literal_small(p):
                raise ArithmeticError(f"Literal rational check disagreed at p={p}")
            if residue:
                pending = p
                if independent_check(p) != residue:
                    raise ArithmeticError(f"Independent residue disagreed at p={p}")
                checked.add(p)
                status = "counterexample"
                witness = {"p": p, "p2_times_difference_mod_p7": residue}
                note = "The independently verified nonzero scaled residue means the rational difference is not in p^5 Z_(p)."
                break
            checked.add(p)
    except Deadline:
        if pending is None:
            note = "The search deadline was reached; only completed primes are listed."
        else:
            status = "error"
            note = f"Independent verification of p={pending} did not finish before its deadline."
    except (ArithmeticError, ValueError, RuntimeError) as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."

    coverage = "Exact set of completed prime inputs: [" + ",".join(
        map(str, sorted(checked))
    ) + "]"
    print(json.dumps({"status": status, "checked": coverage,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
