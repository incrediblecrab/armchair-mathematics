```python
import json
import time
from collections import Counter
from itertools import combinations


def find_witness(n, edges):
    incident = [[] for _ in range(n)]
    for u, v, weight in edges:
        incident[u].append((v, weight))
        incident[v].append((u, weight))

    for u, v in combinations(range(n), 2):
        if len(incident[u]) != 1 or len(incident[v]) != 1:
            continue
        p, a = incident[u][0]
        q, b = incident[v][0]
        if p == q:
            x = ["0"] * n
            x[u], x[v] = b, "-" + a
            return {
                "n": n,
                "edges": edges,  # Each triple is (vertex, vertex, weight symbol).
                "weights": "independent positive reals",
                "eigenvalue": 0,
                "eigenvector": x,
            }
    return None


def verify(w):
    n, x = w["n"], w["eigenvector"]
    if n < 2 or len(x) != n or w["eigenvalue"] != 0 or "0" not in x:
        return False

    A = [[None] * n for _ in range(n)]
    names = set()
    for u, v, a in w["edges"]:
        if not (0 <= u < v < n) or A[u][v] is not None or a in names:
            return False
        names.add(a)
        A[u][v] = A[v][u] = a

    reached = {0}
    for _ in range(n - 1):
        reached |= {j for i in reached for j, a in enumerate(A[i]) if a is not None}
    if len(reached) != n:
        return False

    # A signed weight is nonzero everywhere in the positive weight space.
    nonzero = set(x) - {"0"}
    if not nonzero or not nonzero.issubset(names | {"-" + a for a in names}):
        return False

    # Multiply A*x directly. Each sorted symbol pair denotes a quadratic monomial.
    for row in A:
        coefficients = Counter()
        for a, term in zip(row, x):
            if a is not None and term != "0":
                negative = term.startswith("-")
                b = term[1:] if negative else term
                coefficients[tuple(sorted((a, b)))] += -1 if negative else 1
        if any(coefficients.values()):
            return False
    return True


def search():
    deadline = time.monotonic() + 840
    checked = []

    def result(status, witness, note):
        return {
            "status": status,
            "checked": "Common-neighbor leaf-pair test on connected supports up to "
                       "isomorphism, in order: " + (", ".join(checked) or "none"),
            "witness": witness,
            "note": note,
        }

    # All connected simple supports on two or three vertices, cheapest first.
    supports = (
        ("K2", 2, ((0, 1, "a"),)),
        ("P3", 3, ((0, 1, "a"), (1, 2, "b"))),
        ("K3", 3, ((0, 1, "a"), (1, 2, "b"), (0, 2, "c"))),
    )
    for name, n, edges in supports:
        if time.monotonic() >= deadline:
            return result("none_found", None, "The time limit was reached.")
        w = find_witness(n, edges)
        checked.append(name)
        if w is not None:
            if not verify(w):
                return result("error", None, "Independent symbolic verification failed.")
            return result("counterexample", w,
                          "For every positive weighting, the displayed nonzero "
                          "eigenvector vanishes at the middle vertex.")
    return result("none_found", None, "No support tested contained the obstruction.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
