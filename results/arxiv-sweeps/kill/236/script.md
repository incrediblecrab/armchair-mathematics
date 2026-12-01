```python
import json
import time
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

MAX_A = 64
DEADLINE = time.monotonic() + 880  # Leave time to unwind and print the result.


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Strict reading: a and b are integers with a > b >= 1, and the reduced
# denominator need only divide the bound. Only the infinite limit is tested.
# Search b >= 3 because the paper discusses b = 1, 2; no other cutoff is assumed.
@lru_cache(maxsize=3 * MAX_A)
def row(m):
    """Entry c is (t_c(m), E_c(m)), where E_c(m) = prod_h (4m²-h²)."""
    entries = [None]
    u = e = 1
    x = m * m
    for c in range(1, min(m, MAX_A) + 1):
        poll()
        k = (-1) ** c * (3 * c - 1) * (comb(2 * c - 2, c - 1) // c)
        # Pairing opposite factors in the factorial ratio gives u/(2e).
        entries.append((Fraction(k * u, 2 * e), e))
        u *= x - c * c
        e *= 4 * x - c * c
    return entries


fac = lru_cache(maxsize=6 * MAX_A)(factorial)


def scaled_limit(a, b):
    d = a + b - 2
    end = a + d
    prev_a, prev_b = 0, row(a - 1)[b][0]
    partial = Fraction(0)  # H_(a-1) = 0 by the support of t_a.
    lead = Fraction(0)

    for m in range(a, end + 1):
        poll()
        r = row(m)
        ta, ea = r[a]
        tb, eb = r[b]
        partial += ta * prev_b - prev_a * tb
        prev_a, prev_b = ta, tb

        # D(m²) H_m is sampled at the consecutive-square nodes. The
        # leading Lagrange weight is 1/prod_{j != m}(m-j)(m+j).
        num = 2 * m * fac(m + a - 1)
        den = fac(m - a) * fac(end - m) * fac(m + end)
        if (end - m) % 2:
            den = -den
        lead += partial * Fraction(ea * eb * num, den)

    # By (5.1), H_infinity = lead / 4^d; the conjectured scale is 4^(d+1).
    return 4 * lead


def literal_t(c, m):
    if m < c:
        return Fraction(0)
    return Fraction(
        (-1) ** c * (3 * c - 1) * comb(2 * c - 2, c - 1)
        * factorial(2 * m - c) * factorial(m + c - 1),
        c * factorial(m - c) * factorial(2 * m + c - 1),
    )


def verify_limit(a, b):
    """Certify the limit from the defining recurrence, without assuming (5.1)."""
    if type(a) is not int or type(b) is not int or not a > b >= 1:
        raise ValueError("pair outside the conjecture's domain")

    d = a + b - 2
    values = []
    partial = Fraction(0)
    prev_a = prev_b = Fraction(0)  # Both literal t values at m = 0.
    for n in range(1, a + 4 * d + 2):
        poll()
        ta, tb = literal_t(a, n), literal_t(b, n)
        partial += ta * prev_b - prev_a * tb
        prev_a, prev_b = ta, tb
        if n >= a:
            den = 1
            for c in (a, b):
                for h in range(1, c):
                    poll()
                    den *= 4 * n * n - h * h
            values.append(den * partial)

    # Constant differences of order 2d certify that all 4d+2 consecutive
    # samples D(n²) H_n agree with one polynomial Q(n) of degree <= 2d.
    for _ in range(2 * d):
        poll()
        for i in range(len(values) - 1):
            poll()
            values[i] = values[i + 1] - values[i]
        values.pop()
    top = values[0]
    for v in values:
        poll()
        if v != top:
            raise ArithmeticError("finite sums failed the polynomial certificate")

    # To certify the entire tail, substitute Q(n)/D(n²) into the defining
    # first-difference recurrence. For n > a, each t_c(k), k=n or n-1,
    # has denominator 2E_c(k) and numerator of degree <= 2(c-1) in k.
    # Clearing D(n²)D((n-1)²) therefore gives a polynomial residual of
    # degree <= 4d. It vanishes on the 4d+1 sampled adjacent pairs, hence
    # identically. The base value at a was summed directly, and D(n²)
    # never vanishes for n >= a. Thus the rational function equals H_n
    # there. Its limit is [n^(2d)]Q divided by [n^(2d)]D(n²).
    return top / (factorial(2 * d) * 4 ** d)


def result(status, last, witness, note):
    domain = f"integer pairs with 3 <= b < a <= {MAX_A}"
    if last is None:
        checked = "No pairs completed."
    elif last == (2 * MAX_A - 1, MAX_A):
        checked = f"All {domain}."
    else:
        checked = f"All {domain} and (a+b, a) <= {last} in lexicographic order."
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    last = pair = None
    verifying = False
    try:
        # Fewest interpolation nodes first, then smallest largest node.
        for s in range(7, 2 * MAX_A):
            poll()
            for a in range(s // 2 + 1, min(MAX_A, s - 3) + 1):
                poll()
                b = s - a
                pair = (a, b)
                value = scaled_limit(a, b)
                if value.denominator > 1:
                    verifying = True
                    direct = (1 << (2 * a + 2 * b - 2)) * verify_limit(a, b)
                    if direct.denominator == 1 or direct != value:
                        raise ArithmeticError("independent limit disagrees")
                    witness = {
                        "a": a,
                        "b": b,
                        "scaled_numerator": str(direct.numerator),
                        "scaled_denominator": str(direct.denominator),
                    }
                    return result("counterexample", (s, a), witness,
                                  "The defining recurrence certifies the nonintegral scaled limit.")
                last = (s, a)
    except TimeoutError:
        if verifying:
            return result("error", last, None,
                          f"The deadline interrupted independent verification at {pair}.")
        return result("none_found", last, None,
                      "The time budget expired before the next pair was decided.")
    except (ArithmeticError, ValueError, MemoryError) as exc:
        return result("error", last, None,
                      f"Exact computation failed at {pair}: {type(exc).__name__} ({exc}).")

    return result("none_found", last, None,
                  "The scaled limit was integral for every pair in the stated range.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
