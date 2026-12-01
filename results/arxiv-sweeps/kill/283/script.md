```python
import time

DEADLINE = time.monotonic() + 870

import json
from functools import lru_cache
from math import gcd, isqrt

LO, HI = 31, 150


class TimeUp(Exception):
    pass


def poll(reserve=0):
    if time.monotonic() >= DEADLINE - reserve:
        raise TimeUp


def span(*args):
    for step, value in enumerate(range(*args)):
        if (step & 255) == 0:
            poll()
        yield value


def cases():
    # D is the degree of B(n,i;q). Search increasing cost bands, preferring
    # nontrivial gcd within each band, then increasing D.
    # B(N,k)=B(N,N-k) by the product formula, and gcd(n,i)=gcd(n,n-i).
    # Thus each representative covers its reflection, with no gcd restriction.
    max_d = (HI // 2) * (HI - HI // 2)
    for bits in span((LO - 1).bit_length(), max_d.bit_length() + 1):
        low = max(LO - 1, 1 << (bits - 1))
        high = min(max_d + 1, 1 << bits)
        for coprime in (False, True):
            for degree in span(low, high):
                # Factor D=i*(n-i), taking the smaller factor as i.
                for i in span(1, isqrt(degree) + 1):
                    if degree % i == 0:
                        n = i + degree // i
                        if LO <= n <= HI and (gcd(n, i) == 1) == coprime:
                            yield n, i


def mobius_table():
    mu = [0] * (HI + 1)
    mu[1] = 1
    for d in span(1, HI + 1):
        for m in span(2 * d, HI + 1, d):
            mu[m] -= mu[d]
    return mu


@lru_cache(maxsize=128)
def gaussian(n, k):
    # Cached vectors are read-only to callers, each at most 5626 integers.
    if k == 0:
        return [1]
    prev = gaussian(n, k - 1)
    degree = k * (n - k)
    shift = n - k + 1
    # (1-q^k) B(n,k) = (1-q^shift) B(n,k-1).
    # Only k <= n//2 is requested, so the degree increases at each step.
    a = prev + [0] * (degree + 1 - len(prev))
    for j in span(shift, degree + 1):
        a[j] -= prev[j - shift]
    for j in span(k, degree + 1):
        a[j] += a[j - k]
    return a


def screen(n, i, mu):
    a = gaussian(n, i).copy()
    g = gcd(n, i)
    for d in span(2, g + 1):
        if g % d == 0 and mu[d]:
            b = gaussian(n // d, i // d)
            for j in span(len(b)):
                a[d * j] += mu[d] * b[j]

    # Strict reading: ordinary polynomial divisibility, and every quotient
    # coefficient must be an integer >= 0 (zero coefficients are allowed).
    # Since q^n-1=(q-1)[n]_q, folding modulo q^n-1 preserves the remainder
    # modulo [n]_q. One monic subtraction then gives the ordinary remainder.
    folded = [0] * n
    for j in span(len(a)):
        folded[j % n] += a[j]
    rem = [folded[j] - folded[-1] for j in span(n - 1)]
    if any(rem):
        return {"n": n, "i": i, "remainder_low_to_high": rem}

    # Exact division is now known. (1-q^n)Q=(1-q)A gives the coefficients
    # through deg(A)-(n-1), with only one previous coefficient per residue.
    lanes = [0] * n
    prev = 0
    for j in span(len(a) - n + 1):
        r = j % n
        lanes[r] += a[j] - prev
        if lanes[r] < 0:
            return {"n": n, "i": i, "degree": j, "quotient_coefficient": lanes[r]}
        prev = a[j]
    return None


def factored_mu(m):
    sign = 1
    p = 2
    while p * p <= m:
        poll()
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if m > 1 else sign


def multiply_by_factor(a, exponent):
    size = len(a)
    a.extend([0] * exponent)
    for j in span(size - 1, -1, -1):
        a[j + exponent] -= a[j]


def long_divide(a, b):
    if b[-1] not in (-1, 1):
        raise ArithmeticError("expected a divisor with unit leading coefficient")
    r = a.copy()
    h = len(b) - 1
    q = [0] * max(0, len(r) - h)
    for j in span(len(q) - 1, -1, -1):
        c = r[j + h] * b[-1]
        q[j] = c
        if c:
            for t in span(len(b)):
                r[j + t] -= c * b[t]
    return q, r[:h]


def verify(n, i):
    # Independent of the cached recurrence, Mobius sieve and residue test:
    # expand the defining products in q itself and use ordinary long division.
    if type(n) is not int or type(i) is not int or not 1 <= i < n:
        raise ValueError("out-of-domain verification request")
    a = [0] * (i * (n - i) + 1)
    for d in span(1, i + 1):
        if n % d or i % d:
            continue
        sign = factored_mu(d)
        if not sign:
            continue
        N, k = n // d, i // d
        num, den = [1], [1]
        for j in span(1, k + 1):
            multiply_by_factor(num, d * (N - k + j))
            multiply_by_factor(den, d * j)
        b, rem = long_divide(num, den)
        if any(rem[j] for j in span(len(rem))):
            raise ArithmeticError("a defining Gaussian product did not divide exactly")
        for j in span(len(b)):
            a[j] += sign * b[j]

    q, rem = long_divide(a, [1] * n)
    if any(rem):
        return {"n": n, "i": i, "remainder_low_to_high": rem}
    for j in span(len(q)):
        if q[j] < 0:
            return {"n": n, "i": i, "degree": j, "quotient_coefficient": q[j]}
    return None


def run():
    count, last = 0, None
    full, verifying = False, False
    status, witness = "none_found", None
    try:
        mu = mobius_table()
        for n, i in cases():
            poll(reserve=30)
            candidate = screen(n, i, mu)
            if candidate is not None:
                verifying = True
                direct = verify(n, i)
                if direct != candidate:
                    raise ArithmeticError(f"independent verification disagreed at ({n},{i})")
                status, witness = "counterexample", direct
            count += 1
            last = (n, i)
            if witness is not None:
                note = "Independent expansion of the defining products and long division confirmed the witness."
                break
        else:
            if count != HI**2 // 4 - (LO - 1)**2 // 4:
                raise ArithmeticError("representative count disagreed with the search range")
            full = True
            note = "Every quotient in the stated search range had nonnegative integer coefficients."
    except TimeUp:
        if verifying:
            status = "error"
            note = f"The time limit interrupted independent verification at ({n},{i})."
        else:
            note = "The search stopped at its time limit without a verified counterexample."
    except (ArithmeticError, ValueError, IndexError, RuntimeError, MemoryError) as exc:
        status, witness = "error", None
        note = f"Computation failed ({type(exc).__name__}: {exc})."

    if full:
        checked = f"All {LO} <= n <= {HI}, 1 <= i < n ({count} representatives plus their reflections)."
    elif last is None:
        checked = "No completed pairs."
    else:
        checked = (
            f"First {count} representatives from {LO} <= n <= {HI}, 1 <= i <= n//2, "
            "ordered by (bit_length(D), gcd(n,i)==1, D, i) ascending, "
            f"D=i*(n-i), False before True, through (n,i)={last}; also their reflections (n,n-i)."
        )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
