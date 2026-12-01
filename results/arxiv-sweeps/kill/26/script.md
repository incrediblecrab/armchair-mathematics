```python
import json
import time


def find_witness(tail, head):
    # With one arc of weight a, L(a) = a*M exactly.
    M = [[0, 0], [0, 0]]
    M[head - 1][head - 1] = 1
    M[head - 1][tail - 1] = -1

    # M*e_j is column j. Test whether it is a multiple of e_j.
    for j in range(2):
        if M[1 - j][j] == 0:
            x = [0, 0]
            x[j] = 1
            return {
                "n": 2,
                "arcs": [[tail, head]],
                "right_eigenvector": x,
                "eigenvalue_over_arc_weight": M[j][j],
            }
    return None


def verify(w):
    if w["n"] != 2 or len(w["arcs"]) != 1:
        return False
    tail, head = w["arcs"][0]
    if {tail, head} != {1, 2}:
        return False  # Otherwise the sole arc is not a spanning diverging tree.
    x = w["right_eigenvector"]
    if len(x) != 2 or not any(x) or 0 not in x:
        return False

    # Direct incoming-arc rule: (Lx)_head = a*(x_head - x_tail).
    # Compare coefficients of a, so the identity holds for every a > 0.
    lhs = [0, 0]
    lhs[head - 1] = x[head - 1] - x[tail - 1]
    k = w["eigenvalue_over_arc_weight"]
    return lhs == [k * xi for xi in x]


def search(checked):
    deadline = time.monotonic() + 890
    # Two vertices and one arc is the cheapest admissible case.
    for tail, head in ((1, 2), (2, 1)):
        if time.monotonic() >= deadline:
            return "none_found", None, "The search stopped at its time limit."
        w = find_witness(tail, head)
        checked.append(f"{{{tail}->{head}}}")
        if w is not None:
            if not verify(w):
                return "error", None, "Independent verification rejected the candidate."
            return "counterexample", w, (
                "The displayed right eigenvector has a zero coordinate for every "
                "positive weight on the sole arc."
            )
    return "none_found", None, "Neither one-arc graph yielded a coordinate-axis witness."


if __name__ == "__main__":
    checked = []
    status, witness, note = search(checked)
    print(json.dumps({
        "status": status,
        "checked": "n=2; arc sets tested for all positive weights: "
                   + (", ".join(checked) or "none"),
        "witness": witness,
        "note": note,
    }))
```
