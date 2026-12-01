```python
import json
import time


def find_certificate(k, ell):
    # At bound k+1, at most h least digits match any residue.
    h = max(len(range(r, k + 2, ell)) for r in range(ell))
    rows = [
        tuple(d // ell for d in range(r, k + 1, ell))
        for r in range(ell)
    ]

    # Seek a digit a for which each b(ell*q + a-i), 0 <= i < h,
    # equals the same sum b(q) + ... + b(q-h+1) at bound k.
    target = tuple(range(h))
    for a in range(max(1, h - 1), ell):
        if all(rows[a - i] == target for i in range(h)):
            return a, h
    return None


def verify_from_definition(k, ell, a, h):
    """Verify bounds for all lengths using digit vectors, not the recurrence."""
    if not (ell >= 2 and k >= ell - 1 and 1 <= a < ell and h >= 2):
        return False

    # For n < ell**m, all digits at positions >= m vanish. Write each
    # d_j = ell*v_j + r_j. Fixing the vector v fixes the integer
    # sum(r_j * ell**j), whose ordinary base-ell digits are unique.
    # Thus there are at most h**m representations, even at bound k+1.
    if (k + 1) // ell >= h:
        return False

    # For the m-digit repdigit a, set v_{-1} = v_{m-1} = 0 and choose
    # v_0,...,v_{m-2} freely in range(h). The digits below telescope:
    # sum(d_j * ell**j) = sum(a * ell**j), since the v terms cancel.
    # Check every possible adjacent pair, including the zero boundaries.
    for prev in range(h):
        for curr in range(h):
            d = a - prev + ell * curr
            if not (0 <= d <= k and d // ell == curr):
                return False

    # Each choice is recoverable from the digits, giving h**(m-1)
    # representations already at k. Since ell**(m-1) <= n < ell**m
    # for m-digit n, the bounds force both exponents to be log_ell(h).
    return True


def search():
    deadline = time.monotonic() + 840
    checked = []

    def result(status, note, witness=None):
        return {
            "status": status,
            "checked": "Repdigit certificate tested for (k,ell), in order: "
                       + (", ".join(checked) or "no pairs"),
            "witness": witness,
            "note": note,
        }

    # Increasing k orders pairs by total digit-list size (2*k+3).
    # Break ties by smaller base; the range includes the suggested pair.
    for k in range(1, 6):
        for ell in range(2, k + 2):
            if time.monotonic() >= deadline:
                return result("none_found", "The wall-time guard stopped the search.")

            candidate = find_certificate(k, ell)
            checked.append(f"({k},{ell})")
            if candidate is None:
                continue

            a, h = candidate
            if not verify_from_definition(k, ell, a, h):
                return result("error", "The independent digit-vector proof failed.")

            return result(
                "counterexample",
                f"For every m >= 1 the repdigit has at least {h}^(m-1) "
                f"representations at bound {k}, while every n < {ell}^m has "
                f"at most {h}^m at bound {k+1}, forcing equal exponents.",
                {
                    "ell": ell,
                    "k": k,
                    "k_plus_one": k + 1,
                    "n_m": f"{a} * ({ell}**m - 1) // {ell - 1}",
                    "m_min": 1,
                    "common_exponent": {"log_base": ell, "argument": h},
                },
            )

    return result("none_found", "No tested pair admitted this certificate.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
