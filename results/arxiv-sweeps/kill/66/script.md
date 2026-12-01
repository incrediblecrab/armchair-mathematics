```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import heapq
import json
from math import comb, factorial

# The paper gives no numerical checked range. Extend both axes of the
# suggested test (r <= 30, n <= 100) without claiming any row is novel.
R_MAX = 64
N_MAX = 160
FAMILIES = (("cycle", 6), ("subset", 7))
SEARCH_END = START + 745
VERIFY_END = START + 865  # Leave time to encode and print a verified witness.


def guard(deadline):
    if time.monotonic() >= deadline:
        raise TimeoutError


def next_row(family, r, n, prev):
    cycle = family == "cycle"
    h = r - 1
    scale = factorial(h) if cycle else 1
    row = [0] * (n + 1)
    for k in range(1, n + 1):
        guard(SEARCH_END)
        m = n + h * k - 1
        same_k = prev[k] if k < n else 0
        row[k] = ((m if cycle else k) * same_k
                  + (comb(m, h) * scale) * prev[k - 1])
    return row


def violates(row):
    # Strict reading: the negative interval must be nonempty, may be the
    # whole interior or a singleton, and zeros are forbidden everywhere
    # in the interior. Neither k=1 nor k=n is a difference to be tested.
    phase = 0  # 0: positive prefix; 1: negative interval; 2: positive suffix
    for k in range(2, len(row) - 1):
        guard(SEARCH_END)
        d = row[k] * row[k] - row[k - 1] * row[k + 1]
        if d == 0:
            return True
        if d < 0:
            if phase == 2:
                return True
            phase = 1
        elif phase == 1:
            phase = 2
    return phase == 0


class VerificationError(Exception):
    pass


def verify(family, r, n, expected):
    # Independent definition count. On r*j+e labels, distinguish the block
    # containing label 1. If its size is s, choose its other s-1 labels;
    # in the cycle family also choose one of their (s-1)! cyclic arrangements.
    # The remaining j-1 blocks have excess e-(s-r). No block ordering factor
    # is needed, since every object has exactly one block containing label 1.
    cycle = family == "cycle"
    base_orders = factorial(r - 1) if cycle else 1
    prev = []
    rebuilt = [0]
    for j in range(1, n + 1):
        guard(VERIFY_END)
        cur = []
        for e in range(n - j + 1):
            guard(VERIFY_END)
            labels = r * j + e
            if j == 1:
                count = factorial(labels - 1) if cycle else 1
            else:
                weight = comb(labels - 1, r - 1) * base_orders
                count = weight * prev[e]
                for t in range(1, e + 1):
                    guard(VERIFY_END)
                    # Increase the distinguished size from r+t-1 to r+t.
                    weight *= labels - r - t + 1
                    if not cycle:
                        weight //= r + t - 1  # Exact binomial coefficient ratio.
                    count += weight * prev[e - t]
            cur.append(count)

        # e=n-j gives precisely N=n+(r-1)j in the row under verification.
        rebuilt.append(cur[-1])
        if rebuilt[j] != expected[j]:
            raise VerificationError(
                f"The definition count disagreed for {family} r={r}, n={n}, k={j}."
            )
        prev = cur

    differences = []
    negatives = []
    has_zero = False
    for k in range(2, n):
        guard(VERIFY_END)
        d = rebuilt[k] ** 2 - rebuilt[k - 1] * rebuilt[k + 1]
        differences.append(hex(d))
        if d < 0:
            negatives.append(k)
        elif d == 0:
            has_zero = True

    if has_zero:
        note = "The independently counted row has a zero interior difference."
    elif not negatives:
        note = "The independently counted row has no negative interior difference."
    elif len(negatives) != negatives[-1] - negatives[0] + 1:
        note = "The independently counted row has a positive difference between two negative differences."
    else:
        raise VerificationError(
            f"The independently counted row satisfies the conjecture for {family} r={r}, n={n}."
        )

    return {
        "family": family, "r": r, "n": n, "D": differences,
        "D_encoding": "Signed hexadecimal strings in order k=2 through n-1."
    }, note


def result(status, done, note, witness=None):
    # At most 117 short clauses; only fully classified rows are included.
    ranges = "; ".join(
        f"{family} r={r}: n=3..{hi}"
        for (family, r), hi in sorted(done.items())
    )
    checked = ("All k=2..n-1 in these inclusive ranges: " + ranges
               if ranges else "No complete rows with n>=3.")
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    done = {}
    pending = []
    candidate = None
    try:
        # Keep just the latest row per order and family. The heap streams
        # eligible rows cheapest-estimate first: n products with operand bit
        # lengths roughly proportional to r*n, ignoring logarithmic factors.
        for family, first_r in FAMILIES:
            for r in range(first_r, R_MAX + 1):
                guard(SEARCH_END)
                heapq.heappush(pending, (r * r, 1, r, family, [1]))  # T(0,0)=1

        while pending:
            guard(SEARCH_END)
            _, n, r, family, prev = heapq.heappop(pending)
            row = next_row(family, r, n, prev)
            if n >= 3:
                if violates(row):
                    candidate = f"{family} r={r}, n={n}"
                    witness, note = verify(family, r, n, row)
                    done[family, r] = n
                    return result("counterexample", done, note, witness)
                done[family, r] = n
            if n < N_MAX:
                nxt = n + 1
                heapq.heappush(pending, (nxt ** 3 * r * r, nxt, r, family, row))

    except TimeoutError:
        if candidate is not None:
            return result("error", done, f"Direct verification timed out for {candidate}.")
        return result("none_found", done, "The search cutoff was reached without a refutation in any completed row.")
    except VerificationError as exc:
        return result("error", done, str(exc))
    except MemoryError:
        return result("error", done, "Memory allocation failed before the search completed.")

    return result("none_found", done, "Every row in the finite search box satisfied the strict interval condition.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
