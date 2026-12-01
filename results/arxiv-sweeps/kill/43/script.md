```python
import json
import time
from math import isqrt, perm


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise TimeoutError


def shorter_period_candidate(A, modulus, predicted, deadline):
    residues = [1]
    for n in range(1, 2 * predicted + 1):
        check_time(deadline)
        # Order k-1 companions in the cycle containing n, then permute the rest.
        count = sum(perm(n - 1, k - 1) * residues[n - k] for k in A if k <= n)
        residues.append(count % modulus)

    for d in range(1, predicted):
        check_time(deadline)
        if residues[d:] == residues[:-d]:
            return d
    return None


def verify_from_definition(A, p, e, L, predicted):
    if p < 3 or p % 2 == 0 or any(p % d == 0 for d in range(3, isqrt(p) + 1, 2)):
        return False
    if e < 1 or 1 not in A or p in A or any(k < 1 for k in A):
        return False
    if predicted != p**e:  # Odd prime with 1 in A has positive sign.
        return False

    # Every k-cycle is a relabeling of j -> (j+1) mod k. Check every
    # allowed cycle type, not just cycles appearing in the computed prefix.
    for k in A:
        if any((j + 1) % k != j for j in range(k)):
            return False

    # Thus every admissible permutation fixes every point. Conversely, 1 in A
    # admits the identity at every size, including the empty identity at n=0.
    return L == 1 and L < predicted


def search():
    deadline = time.monotonic() + 870
    A = frozenset({1})
    e = 1
    completed = []

    def result(status, note, witness=None):
        return {
            "status": status,
            "checked": (
                f"Finite A={{1}}, e=1, p in {completed}; exact residues for "
                "every integer 0 <= n <= 2*p for each listed prime."
            ),
            "witness": witness,
            "note": note,
        }

    try:
        # The singleton interval is outside the reported r >= 2 sweep.
        # Search the odd-prime branch in increasing modulus order.
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
            modulus = p**e
            predicted = modulus
            L = shorter_period_candidate(A, modulus, predicted, deadline)
            completed.append(p)
            if L is None:
                continue
            check_time(deadline)
            if not verify_from_definition(A, p, e, L, predicted):
                return result("error", "Independent all-size verification failed.")
            return result(
                "counterexample",
                "Only the identity is admissible at every size, so the least positive period is 1.",
                {"A": sorted(A), "p": p, "e": e, "L": L, "predicted_period": predicted},
            )
    except TimeoutError:
        return result("none_found", "The time budget expired before a witness was verified.")

    return result("none_found", "No shorter period matched a completed prefix.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
