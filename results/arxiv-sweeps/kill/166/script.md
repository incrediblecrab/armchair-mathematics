```python
import sys
import time

DEADLINE = time.monotonic() + 870  # Leave 30 seconds for reporting and shutdown.
sys.dont_write_bytecode = True

import json
from fractions import Fraction
from math import isqrt

LIMIT = 100_000


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def odd_primes():
    composite = bytearray(LIMIT + 1)
    for p in range(3, LIMIT + 1, 2):
        check_time()
        if not composite[p]:
            yield p
            for n in range(p * p, LIMIT + 1, 2 * p):
                check_time()
                composite[n] = 1


def characteristic(p):
    """Integer coefficients in descending order; divide by the lead for det(xI-M)."""
    q = p * p
    v = q * q + q + 1
    den = (q + 1) ** 2 * v**2
    sa, sb = v**2, (q + 1) ** 4  # den*a and den*b

    # Entries of den*M.
    a, b, c = sb * p, den * (p - 1), sb * (v - p)
    d, e, f = sa * (p - 1), sb * p, sa * (v - p)
    g, h, i = sa * p, sb * p, sa * (v - p - 1)

    minor = e * i - f * h
    minors = a * e - b * d + a * i - c * g + minor
    det = a * minor - b * (d * i - f * g) + c * (d * h - e * g)
    return den**3, -(a + e + i) * den**2, minors * den, -det


def cubic_sturm(poly):
    a, b, c, d = poly
    chain = [poly, (3 * a, 2 * b, c)]
    # The negative remainder, multiplied by the positive factor 9*a.
    u, v = 2 * b * b - 6 * a * c, b * c - 9 * a * d
    if u:
        chain.append((u, v))
        # The next negative remainder multiplied by u^2.
        w = -3 * a * v * v + 2 * b * u * v - c * u * u
        if w:
            chain.append((w,))
    elif v:
        chain.append((v,))
    return chain


def evaluate(poly, x):
    y = poly[0]
    for c in poly[1:]:  # At most three iterations.
        y = y * x + c
    return y


def variations(chain, x=None):
    previous = changes = 0
    for poly in chain:  # At most four polynomials; None means positive infinity.
        y = poly[0] if x is None else evaluate(poly, x)
        sign = (y > 0) - (y < 0)
        if sign:
            changes += previous == -sign
            previous = sign
    return changes


def refuting_root(poly):
    # Strict reading: only q=p^2 and odd primes; equality refutes rho(M)<1.
    # M is positive, so Perron-Frobenius makes a real root >= 1 necessary
    # and sufficient for refutation, regardless of any proposed test vector.
    if sum(poly) == 0:
        return 1, 1

    chain = cubic_sturm(poly)
    lo = 1
    vl, vr = variations(chain, lo), variations(chain)
    if vl == vr:
        return None
    if vl < vr:
        raise ArithmeticError("negative Sturm count")

    # Strictly beyond the Cauchy root bound; neither endpoint is a root.
    hi = 2 + max(abs(c) for c in poly[1:]) // poly[0]
    while vl - vr > 1:
        check_time()
        mid = (Fraction(lo) + hi) / 2
        if evaluate(poly, mid) == 0:
            return mid, mid
        vm = variations(chain, mid)
        if not vr <= vm <= vl:
            raise ArithmeticError("inconsistent Sturm subdivision")
        if vm > vr:
            lo, vl = mid, vm  # Keep the rightmost root, which is simple for M > 0.
        else:
            hi, vr = mid, vm
    return lo, hi


def verify(p, poly, bounds):
    check_time()
    if not 3 <= p <= LIMIT or p % 2 == 0:
        raise ValueError("candidate outside the odd-prime search domain")
    for d in range(2, isqrt(p) + 1):
        check_time()
        if p % d == 0:
            raise ValueError("candidate is composite")

    # Rebuild from the stated rational entries, not the scaled search matrix.
    q = p**2
    v = 1 + q * (q + 1)
    a = Fraction(1, (q + 1) ** 2)
    b = Fraction(q + 1, v) ** 2
    matrix = (
        (b * p, p - 1, b * (v - p)),
        (a * (p - 1), b * p, a * (v - p)),
        (a * p, b * p, a * (v - p - 1)),
    )

    def det_at(x):
        check_time()
        (a, b, c), (d, e, f), (g, h, i) = (
            tuple((x if r == s else 0) - row[s] for s in range(3))
            for r, row in enumerate(matrix)
        )
        return a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h

    # Three direct determinant evaluations uniquely reconstruct the monic cubic.
    constant = det_at(0)
    plus = det_at(1) - 1 - constant
    minus = det_at(-1) + 1 - constant
    direct = (Fraction(1), (plus + minus) / 2, (plus - minus) / 2, constant)
    if direct != tuple(Fraction(c, poly[0]) for c in poly):
        raise ArithmeticError("independent characteristic polynomials disagree")

    lo, hi = bounds
    if not 1 <= lo <= hi:
        raise ArithmeticError("invalid root bounds")
    if lo == hi:
        if det_at(lo) != 0:
            raise ArithmeticError("proposed exact root is not an eigenvalue")
        certificate = {"kind": "exact_root", "x": str(lo), "det": "0"}
    else:
        left, right = det_at(lo), det_at(hi)
        trace = sum(matrix[j][j] for j in range(3))
        # Opposite signs imply one or three roots inside, counting multiplicity.
        # Three would have sum > 3*lo, contradicting the directly checked trace.
        if left * right >= 0 or trace > 3 * lo:
            raise ArithmeticError("direct determinant and trace do not certify isolation")
        certificate = {
            "kind": "isolating_open_interval",
            "lo": str(lo), "hi": str(hi),
            "det_lo": str(left), "det_hi": str(right), "trace": str(trace),
        }
    return {
        "p": p, "q": q,
        "det_xI_minus_M_descending": [str(c) for c in direct],
        "root_certificate": certificate,
    }


def main():
    end = 2
    status, witness = "none_found", None
    note = "Every checked matrix had spectral radius strictly less than one."
    try:
        for p in odd_primes():
            check_time()
            poly = characteristic(p)
            bounds = refuting_root(poly)
            if bounds is not None:
                witness = verify(p, poly, bounds)
                end, status = p, "counterexample"
                note = "The independent determinant check certifies a real eigenvalue at least one."
                break
            end = p
        else:
            end = LIMIT
    except TimeoutError:
        note = "The wall-time guard stopped the search, and only fully decided primes are included."
    except (ArithmeticError, ValueError, MemoryError) as exc:
        status, witness = "error", None
        note = f"The exact check failed with {type(exc).__name__}: {exc}."

    checked = (f"All odd primes p with 3 <= p <= {end}, in ascending order, with q=p^2"
               if end >= 3 else "No odd prime was fully checked")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
