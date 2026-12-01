```python
import json
import time
from fractions import Fraction
from math import isqrt, prod

START = time.monotonic()
SEARCH_DEADLINE = START + 700
VERIFY_DEADLINE = START + 875
MAX_P = 10_007


def independent_difference(p):
    base = Fraction(-1024, 3125)
    half = Fraction(1, 2)
    shifts = tuple(Fraction(n, 10) for n in (7, 9, 11, 13))
    power = half_over_factorial = Fraction(1)
    half_over_shift = [Fraction(1) for _ in shifts]
    total = Fraction(0)

    for k in range(p):
        if time.monotonic() >= VERIFY_DEADLINE:
            raise TimeoutError(f"Independent verification at p={p} reached its deadline.")

        # Pair each of the nine upper Pochhammer products with a lower product:
        # five with k!, and one with each of the four shifted Pochhammers.
        if k:
            j = k - 1
            upper = half + j
            power *= base
            half_over_factorial *= upper / k
            for i, shift in enumerate(shifts):
                half_over_shift[i] *= upper / (shift + j)

        q = 32 + 416*k + 2173*k**2 + 5464*k**3 + 5532*k**4
        total += q * power * half_over_factorial**5 * prod(half_over_shift)

    return total - 32*p**2


def result(status, last, note, witness=None):
    checked = "No primes" if last is None else f"All primes p with 11 <= p <= {last}"
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    last = None
    term = Fraction(1)
    total = Fraction(0)

    try:
        for k in range(MAX_P):
            if time.monotonic() >= SEARCH_DEADLINE:
                return result("none_found", last, "The search reached its time reserve.")

            if k:
                # Exact ratio a(k)/a(k-1) after clearing the fractional shifts.
                t = 10*k
                term *= Fraction(
                    -32 * (2*k - 1)**9,
                    5 * k**5 * (t - 3) * (t - 1) * (t + 1) * (t + 3),
                )
            total += term * ((((5532*k + 5464)*k + 2173)*k + 416)*k + 32)

            p = k + 1
            if p < 11 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
                continue

            # Fraction reduces the full difference before either divisibility test.
            delta = total - 32*p*p
            if delta.denominator % p == 0 or delta.numerator % (p**5) != 0:
                direct = independent_difference(p)
                # Equivalently, failure means p remains below the bar in delta/p^5.
                if direct != delta or (direct / p**5).denominator % p != 0:
                    return result("error", last, f"Independent verification disagreed at p={p}.")
                return result(
                    "counterexample", p,
                    "A and B are hexadecimal integers giving the independently verified reduced difference A/B.",
                    {"p": p, "A": hex(direct.numerator), "B": hex(direct.denominator)},
                )
            last = p

    except TimeoutError as exc:
        return result("error", last, str(exc))
    except (ArithmeticError, MemoryError) as exc:
        return result("error", last, f"The exact computation stopped with {type(exc).__name__}.")

    return result("none_found", last, "Every prime in the stated range satisfied the congruence.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
