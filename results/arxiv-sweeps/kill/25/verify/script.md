```python
import json
import re

import sympy as sp


WITNESS = """{"n": 3, "edges": [[0, 1, "a"], [1, 2, "b"]], "weights": "independent positive reals", "eigenvalue": 0, "eigenvector": ["b", "0", "-a"]}"""


def check(w):
    n = w["n"]
    if type(n) is not int or n < 2:
        return False, "The graph must have at least two vertices."

    A = sp.zeros(n)
    weights = {}
    for i, j, name in w["edges"]:
        if not all(type(k) is int and 0 <= k < n for k in (i, j)):
            return False, "An edge endpoint is outside the vertex set."
        if i == j or A[i, j] != 0:
            return False, "The graph contains a loop or a repeated undirected edge."
        if not isinstance(name, str) or not name.isidentifier() or name in weights:
            return False, "Each edge must name a distinct weight variable."
        weights[name] = sp.Symbol(name, positive=True)
        A[i, j] = A[j, i] = weights[name]

    if len(A.connected_components()) != 1:
        return False, "The graph is disconnected."

    def scalar(value):
        token = str(value)
        if re.fullmatch(r"[+-]?[0-9]+", token):
            return sp.Integer(int(token))
        if token in weights:
            return weights[token]
        if token.startswith("-") and token[1:] in weights:
            return -weights[token[1:]]
        raise ValueError("A witness scalar is not an integer or a signed edge weight.")

    if len(w["eigenvector"]) != n:
        return False, "The proposed eigenvector has the wrong dimension."
    try:
        lam = scalar(w["eigenvalue"])
        v = sp.Matrix([scalar(x) for x in w["eigenvector"]])
    except ValueError as exc:
        return False, str(exc)

    if any(sp.expand(r) != 0 for r in A * v - lam * v):
        return False, "The proposed eigenpair does not satisfy the eigenvector equation identically."
    if not any(x.is_nonzero is True for x in v):
        return False, "The proposed vector is not certified nonzero for every positive weighting."

    for i, x in enumerate(v):
        if x == 0:
            return True, (
                f"For every positive weighting the verified eigenvector for eigenvalue {lam} "
                f"has zero at vertex {i}, so the no-zero-coordinate requirement fails "
                "on the entire positive orthant."
            )
    return False, "The proposed eigenvector has no identically zero coordinate."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
