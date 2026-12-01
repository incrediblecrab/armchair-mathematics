```python
import json
import time
from fractions import Fraction

DEADLINE = time.monotonic() + 870


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError("The time budget expired before the search completed.")


def fails(w, d, e):
    residue_sum = weight_sum = 0
    for wi in w:
        check_time()
        if wi % e != 0 and (d - wi) % e != 0:
            residue_sum += wi % e
            weight_sum += wi
    # Multiply both sides by the positive integer e*d.
    return d * residue_sum < (e + d % e) * weight_sum


def verify(case):
    check_time()
    n, w, d, e = (case[k] for k in ("n", "w", "d0", "e"))
    if n != 2 or len(w) != n or not all(
        type(k) is int and k >= 1 for k in (n, d, e, *w)
    ):
        raise ValueError("The candidate is not in the expected binary domain.")

    # Rebuild the submitted polynomial as A*x1^2 + B*x1*x2 + C*x2^2.
    coeff = [0, 0, 0]
    for term in case["g"]:
        check_time()
        c = term["coefficient"]
        a, b = term["exponents"]
        if not all(type(k) is int for k in (a, b, c)) or min(a, b) < 0:
            raise ValueError("The candidate has an invalid polynomial term.")
        if a + b != 2 or a * w[0] + b * w[1] != d:
            raise ValueError("A term is not quadratic with the claimed weighted degree.")
        coeff[a] += c
    C, B, A = coeff
    # The gradient is (2*A*x1+B*x2, B*x1+2*C*x2). Its common zero set
    # over C is exactly the origin iff this linear system is nonsingular.
    if 4 * A * C - B * B == 0:
        raise ValueError("The gradient does not vanish only at the origin.")

    lhs = weight_share = Fraction(0)
    for wi in w:
        check_time()
        q = Fraction(wi, e)
        if q.denominator != 1 and Fraction(d - wi, e).denominator != 1:
            lhs += q - (q // 1)
            weight_share += Fraction(wi, d)
    q = Fraction(d, e)
    rhs = (1 + q - (q // 1)) * weight_share
    if lhs >= rhs:
        raise ValueError("Direct fraction arithmetic did not confirm a strict failure.")
    return lhs, rhs


def main():
    # No enumerated range was reported. Start with the suggested sparse
    # quadratic and scan e from 1. Strict reading: e may exceed d0, and
    # the multiplier is the printed 1+{d0/e}.
    w, d = [1, 1], 2
    g = [
        {"coefficient": 1, "exponents": [2, 0]},
        {"coefficient": 1, "exponents": [0, 2]},
    ]
    last = 0
    status, witness = "none_found", None
    note = "No strict failure occurred in the checked range."
    try:
        for e in range(1, d + 2):
            check_time()
            failure = fails(w, d, e)
            last = e
            if failure:
                candidate = {"n": 2, "w": w, "d0": d, "g": g, "e": e}
                lhs, rhs = verify(candidate)
                status, witness = "counterexample", candidate
                note = f"The gradient vanishes only at the origin, but {lhs} < {rhs}."
                break
    except (TimeoutError, ValueError) as exc:
        status, witness, note = "error", None, str(exc)

    span = f"all integers 1 <= e <= {last}" if last else "no completed e"
    print(json.dumps({
        "status": status,
        "checked": f"n=2, w=(1,1), d0=2, g=x1^2+x2^2; {span}",
        "witness": witness,
        "note": note,
    }))


if __name__ == "__main__":
    main()
```
