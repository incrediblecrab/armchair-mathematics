```python
import json

from sympy import Matrix, Rational, Symbol, zeros


WITNESS = """{"n": 2, "arcs": [[1, 2]], "right_eigenvector": [0, 1], "eigenvalue_over_arc_weight": 1}"""


def check(data):
    n, arcs = data["n"], data["arcs"]
    if n < 2 or len(arcs) != 1:
        return False, "This single-arc certificate requires at least two vertices and exactly one arc."

    tail, head = arcs[0]
    # The sole arc is itself a diverging tree rooted at its tail.
    if tail == head or {tail, head} != set(range(1, n + 1)):
        return False, "The sole arc does not form a spanning diverging tree on the stated vertices."

    w = Symbol("w", positive=True)
    L = zeros(n)
    L[head - 1, tail - 1] -= w
    L[head - 1, head - 1] += w

    v = Matrix(data["right_eigenvector"])
    lam = Rational(data["eigenvalue_over_arc_weight"]) * w
    if v.shape != (n, 1) or v == zeros(n, 1) or L * v != lam * v:
        return False, "The claimed vector and eigenvalue do not form a right eigenpair."

    # L/w is an exact constant matrix, so its eigenspaces apply to every w > 0.
    spectrum = (L / w).eigenvects()
    if any(multiplicity != 1 for _, multiplicity, _ in spectrum):
        return True, "The spectrum has a repeated eigenvalue for every positive arc weight."

    for ratio, _, basis in spectrum:
        u = basis[0]  # Every nonzero vector in this eigenspace is a nonzero multiple of u.
        values = set(u)
        if 0 in values:
            defect = "has a zero coordinate"
        elif 1 < len(values) < n:
            defect = "is nonconstant but has repeated coordinates"
        else:
            continue
        return True, (
            f"For every w > 0, the right eigenvector {list(u)} for eigenvalue {w * ratio} "
            f"{defect}, so no nonzero polynomial in w can exclude all failures."
        )

    return False, "All three separation properties hold for every positive arc weight."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
