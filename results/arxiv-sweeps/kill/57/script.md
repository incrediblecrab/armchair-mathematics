```python
import json
import time

DEADLINE = time.monotonic() + 890


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def verify_small_quotient(n, predicted_order):
    """Independently enumerate the quotient vertices from the definition."""
    if n < 2:
        raise ValueError("The proposed length is below two.")
    for d in range(2, n):
        check_time()
        if n % d == 0:
            raise ValueError("The proposed length is composite.")

    vertices = []
    for x in range(1, (1 << n) - 1):  # Exclude exactly the two constant words.
        check_time()
        word = f"{x:0{n}b}"
        # Least rotation is only a class label, not a choice of GKS representative.
        for shift in range(1, n):
            check_time()
            if word[shift:] + word[:shift] < word:
                break
        else:
            if len(vertices) == 2:
                raise ValueError("Direct enumeration found a third distinct class.")
            vertices.append(word)

    if len(vertices) != predicted_order:
        raise ValueError("Direct enumeration disagreed with the predicted quotient order.")
    return {"n": n, "all_vertices_by_least_rotation": vertices}


def search():
    checked = []

    def result(status, witness, note):
        lengths = ", ".join(map(str, checked)) or "none"
        return {
            "status": status,
            "checked": f"Prime lengths screened by exact quotient order: {lengths}.",
            "witness": witness,
            "note": note,
        }

    try:
        # Strict reading: all primes qualify, and a simple cycle needs at least
        # three distinct vertices. Stop at the first verified counterexample.
        for n in (2, 3, 5, 29):
            check_time()
            # For prime n, a nonidentity rotation fixing a word would force
            # all bits equal. Each nonconstant orbit therefore has size n.
            order = ((1 << n) - 2) // n
            if order < 3:
                witness = verify_small_quotient(n, order)
                checked.append(n)
                return result(
                    "counterexample",
                    witness,
                    "The quotient has fewer than three vertices, so it has no simple Hamilton cycle even before requiring the retained chain edges.",
                )
            checked.append(n)
    except TimeoutError:
        return result("none_found", None, "The wall-time guard stopped the search.")
    except ValueError as exc:
        return result("error", None, str(exc))

    return result("none_found", None, "No quotient-order obstruction was found.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
