```python
from time import monotonic

DEADLINE = monotonic() + 880  # Leave time for unwinding and printing.
import json
from math import gcd, isqrt

LO = 10**10
HI = LO + 1000
RES = 648798 % 720
TABLE_CAP = 2_000_000


class DeadlineReached(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise DeadlineReached


def build_terms():
    """All z²(1+u²) <= HI, including zero."""
    r = isqrt(HI)
    # For each z >= 1 there are at most 1 + floor(r/z) choices.
    # Grouping z by bit length bounds the harmonic sum by r*r.bit_length().
    # The independent verifier's (y,t) table obeys the same bound.
    if 1 + r * (1 + r.bit_length()) > TABLE_CAP:
        raise ValueError("the configured window exceeds the table budget")
    terms = {0}
    for z in range(1, r + 1):
        tick()
        zz = z * z
        for u in range(isqrt(HI // zz - 1) + 1):
            tick()
            terms.add(zz * (1 + u * u))
    return terms


def trial_primes():
    limit = 0
    while (limit + 1) ** 3 <= HI:
        tick()
        limit += 1
    sieve = bytearray(b"\x01") * (limit + 1)
    result = []
    for p in range(2, limit + 1):
        tick()
        if sieve[p]:
            result.append((p, p**3))
            for j in range(p * p, limit + 1, p):
                tick()
                sieve[j] = 0
    return result


def square_part(a, primes):
    """Largest d with d² dividing the positive integer a."""
    d = 1
    for p, cube in primes:
        tick()
        if cube > a:
            break
        if a % p == 0:
            e = 0
            while a % p == 0:
                tick()
                a //= p
                e += 1
            d *= p ** (e // 2)
    # All smaller primes were removed. The remainder has at most two
    # prime factors with multiplicity, so only a perfect square matters.
    s = isqrt(a)
    return d * s if s * s == a else d


def divisors(a):
    for k in range(1, isqrt(a) + 1):
        tick()
        q, r = divmod(a, k)
        if r == 0:
            yield k
            if q != k:
                yield q


def represented(n, terms, primes):
    # Strict domain: n is positive; all five variables are arbitrary
    # integers, including zero. Absolute values preserve all five terms.
    if isqrt(n) ** 2 == n:
        return True  # x=0, y=1, t=sqrt(n); conversely x=0 gives a square.

    # x=1: n-1 is the sum of two members of exactly the same sparse set.
    total = n - 1
    for a in terms:
        tick()
        if total - a in terms:
            return True

    # v=|yt|. Then n-v² = x²(1+y²+z²(1+u²)), so x divides
    # square_part(n-v²). This enumerates only admissible x, not all x.
    for v in range(isqrt(n - 1) + 1):
        tick()
        rest = n - v * v
        d = square_part(rest, primes)
        if d == 1:
            continue
        for x in divisors(d):
            tick()
            if x == 1:
                continue
            b = rest // (x * x) - 1
            # At v=0 take t=0 and allow every y, including zero.
            ys = divisors(v) if v else range(isqrt(b) + 1)
            for y in ys:
                tick()
                if b - y * y in terms:
                    return True
    return False


def independent_representation(n):
    """Fresh enumeration of the defining sum; no search tables or factors."""
    root = isqrt(n)
    if root * root == n:
        return (0, 1, 0, root, 0)

    for x in range(1, root + 1):
        tick()
        xx = x * x
        budget = n - xx
        bound = isqrt(budget) // x
        wanted = None

        # For small x, stream the (y,t) side into one bounded table.
        # Its keys are the exact amounts needed from (xz)²+(xzu)².
        if x <= 512:
            wanted = {budget: (0, 0)} if budget % xx == 0 else {}
            for y in range(1, bound + 1):
                tick()
                b = budget - (x * y) ** 2
                tmax = isqrt(b) // y
                period = x // gcd(x, y)
                for s in range(min(period, tmax + 1)):
                    tick()
                    # yt is constant modulo x on this progression. Both
                    # remaining terms must in fact be divisible by x².
                    if (b - (y * s) ** 2) % x:
                        continue
                    for t in range(s, tmax + 1, period):
                        tick()
                        rem = b - (y * t) ** 2
                        if rem % xx == 0:
                            wanted[rem] = (y, t)
            if not wanted:
                continue

        for z in range(bound + 1):
            tick()
            xz = x * z
            zz = xz * xz
            umax = isqrt(budget - zz) // xz if xz else 0
            for u in range(umax + 1):
                tick()
                used = zz + (xz * u) ** 2
                if wanted is not None:
                    pair = wanted.get(used)
                    if pair is not None:
                        y, t = pair
                        return (x, y, z, t, u)
                else:
                    # For large x there are few y. Solve directly for t²
                    # instead of building a table; y=0 is separate.
                    rem = budget - used
                    if rem == 0:
                        return (x, 0, z, 0, u)
                    for y in range(1, isqrt(rem) // x + 1):
                        tick()
                        q, r = divmod(rem, y * y)
                        if r == 0:
                            t = isqrt(q - xx)
                            if t * t == q - xx:
                                return (x, y, z, t, u)
    return None


def main():
    last = [LO, LO]
    status, witness = "none_found", None
    note = "Every target in the window has an exact representation."
    verifying = None
    try:
        terms = build_terms()
        primes = trial_primes()
        # The nearby form's miss determines priority only, not the domain.
        # Within each priority group visit the smallest targets first.
        for group in (0, 1):
            for n in range(LO + 1, HI + 1):
                tick()
                if (n % 720 == RES) != (group == 0):
                    continue
                if not represented(n, terms, primes):
                    verifying = n
                    rep = independent_representation(n)
                    if rep is not None:
                        x, y, z, t, u = rep
                        if x*x + (x*y)**2 + (x*z)**2 + (y*t)**2 + (x*z*u)**2 != n:
                            raise ArithmeticError("invalid independent representation")
                        raise ArithmeticError(f"search missed representation {rep} of {n}")
                    status, witness = "counterexample", {"n": n}
                    note = "Independent exhaustive enumeration confirmed that this positive integer has no representation."
                last[group] = n
                if witness is not None:
                    break
            if witness is not None:
                break
    except DeadlineReached:
        if verifying is None:
            note = "The time budget expired; only completed targets are counted."
        else:
            note = f"Independent verification of {verifying} timed out, so it is not counted or reported as a counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation stopped with {type(exc).__name__}: {exc}."

    checked = (
        f"{{n: {LO} < n <= {last[0]}, n % 720 == {RES}}} union "
        f"{{n: {LO} < n <= {last[1]}, n % 720 != {RES}}}, for integer n"
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
