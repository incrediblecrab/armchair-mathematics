```python
import json
import time
from itertools import combinations

DEADLINE = time.monotonic() + 840


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def verify(n, r, expected):
    check_time()
    if not 0 <= r <= n:
        raise ValueError("The candidate is outside the stated domain.")

    ground = range(1, n + 1)
    choices = combinations(ground, r)
    basis = next(choices, None)
    if basis is None or next(choices, None) is not None:
        raise ValueError("Verification did not find exactly one possible basis.")

    # This exhausts the class: its only nonempty basis family is {basis}.
    # Exchange holds because A = B for every pair of bases, so A minus B is empty.
    bases = [list(basis)]
    basis_set = set(basis)
    circuits = []
    for size in range(n + 1):
        check_time()
        for subset in combinations(ground, size):
            check_time()
            s = set(subset)
            if s <= basis_set:
                continue
            # Containment in a basis is downward closed, so it suffices to
            # test every one-element deletion for inclusion-minimality.
            for x in s:
                check_time()
                if not (s - {x} <= basis_set):
                    break
            else:
                circuits.append(list(subset))

    b, c = len(bases), len(circuits)
    if (b, c) != expected or b >= c:
        raise ValueError("Direct enumeration did not confirm the strict inequality.")
    totals = {"matroids": 1, "basis_sum": b, "circuit_sum": c}
    return {
        "n": n, "r": r,
        "sole_matroid": {"bases": bases, "circuits": circuits},
        "labelled": totals, "up_to_permutation": totals,
    }


def search():
    checked = []

    def result(status, note, witness=None):
        return {
            "status": status,
            "checked": "Complete (n,r) classes under both conventions: "
                       + (", ".join(checked) or "none"),
            "witness": witness,
            "note": note,
        }

    # Strict reading: include n=0, rank zero, full rank, and loops. Since the
    # counting convention is unspecified, require the same pair to refute both.
    # No prior range was reported. Start with the one-matroid classes, by size.
    try:
        for n in range(4):
            check_time()
            for r in ((0, n) if n else (0,)):
                check_time()
                # The unique basis is empty or all of E. The circuits are
                # exactly the singletons outside it, under either convention.
                b, c = 1, n - r
                witness = verify(n, r, (b, c)) if b < c else None
                checked.append(f"({n},{r})")
                if witness is not None:
                    return result("counterexample",
                                  "The sole matroid has more circuits than bases under both conventions.",
                                  witness)
    except TimeoutError:
        return result("none_found", "The time limit was reached before a counterexample was verified.")
    except ValueError as exc:
        return result("error", str(exc))
    return result("none_found", "No checked class refuted the inequality.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
