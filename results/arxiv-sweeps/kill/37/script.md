```python
import json
import time
from itertools import count


def leading_digit_test(ell, cap):
    # Write n_m = ell*q - 1, where q = ell**(m-1). No weight above q fits.
    # A digit below ell-1 at weight q leaves at least 2*q-1 to represent.
    # The lower positions supply at most cap*(q-1)/(ell-1), at most 2*q-2
    # under this test. Thus the leading digit is forced, leaving q-1 = n_(m-1).
    return ell - 1 <= cap <= 2 * (ell - 1)


def verify_from_definition(ell, k):
    if ell < 2 or k < ell - 1:
        return False

    # Independently strip digits from the opposite end. Since
    # n_m = ell*n_(m-1) + (ell-1), every representation must start at
    # the units position with one of the digits enumerated here.
    for cap in (k, k + 1):
        units = [d for d in range(cap + 1) if d % ell == ell - 1]
        if units != [ell - 1]:
            return False

    # Removing that digit is a bijection onto representations of n_(m-1).
    # At n_0 = 0 only the all-zero sequence is possible, proving uniqueness
    # for every m by induction. Ordinary expansions give b(n) >= 1 globally.
    return True


def search():
    deadline = time.monotonic() + 870
    checked = "No pairs tested."
    try:
        for k in count(1):  # Smallest digit bounds first.
            for ell in range(2, k + 2):
                if time.monotonic() >= deadline:
                    return dict(status="none_found", checked=checked, witness=None,
                                note="The time budget expired without a certificate.")

                forced = leading_digit_test(ell, k + 1)
                checked = (
                    "Tested the leading-digit criterion on n_m=ell**m-1 for all "
                    f"admissible (k,ell) through ({k},{ell}) inclusive in lexicographic order."
                )
                if not forced:
                    continue
                if not verify_from_definition(ell, k):
                    raise ArithmeticError("independent units-digit verification failed")

                return dict(
                    status="counterexample",
                    checked=checked,
                    witness={"ell": ell, "k": k, "bounds": [k, k + 1],
                             "n_m": f"{ell}**m - 1", "m_min": 2,
                             "forced_units_digit": ell - 1,
                             "counts_on_subsequence": [1, 1], "liminfs": [0, 0]},
                    note="Both counts equal one on this unbounded subsequence and are at least one everywhere, so both lower exponents are zero.",
                )
    except Exception as exc:
        return dict(status="error", checked=checked, witness=None,
                    note=f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
