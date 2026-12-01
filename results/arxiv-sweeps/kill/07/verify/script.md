```python
import json

WITNESS = '{"a": [3, 3, 3, 5, 4], "b": [3, 3, 3, 4, 5]}'


def admissible(parts):
    return (
        isinstance(parts, list)
        and bool(parts)
        and all(type(p) is int and p > 0 for p in parts)
        and (parts == [1] or (parts[0] >= 2 and parts[-1] >= 2))
    )


def polynomial(parts, k):
    # Number the spine vertices first, then the leaves, so every parent precedes its children.
    parent = [-1] + list(range(len(parts) - 1))
    for i, p in enumerate(parts):
        parent.extend([i] * (p - 1))

    n = len(parent)
    colors = [0] * n
    coeff = [0] * (n * (k - 1) + 1)

    def visit(v, total):
        if v == n:
            coeff[total] += 1
            return
        for c in range(k):
            if v == 0 or c != colors[parent[v]]:
                colors[v] = c
                visit(v + 1, total + c)

    visit(0, 0)
    return coeff


def listed(a, b):
    for left, right in ((a, b), (b, a)):
        for x in (left, left[::-1]):
            for y in (right, right[::-1]):
                if (x, y) == ([5, 4, 3], [4, 5, 3]):
                    return True
                if len(x) == 5:
                    j = x[1]
                    if (x, y) == ([5, j, j, 4, 3], [4, j, j, 5, 3]):
                        return True
    return False


def check(witness):
    a, b = witness["a"], witness["b"]
    if not (admissible(a) and admissible(b)):
        return False, "At least one sequence violates the conditions on its parts."
    if sum(a) != sum(b):
        return False, "The sequences have different sums."

    p2a, p2b = polynomial(a, 2), polynomial(b, 2)
    p3a, p3b = polynomial(a, 3), polynomial(b, 3)
    if p2a == p2b:
        return False, "The two-color polynomials agree."
    if p3a != p3b:
        return False, "The three-color polynomials differ."
    if listed(a, b):
        return False, "The pair is listed up to the allowed symmetries."

    d = next(i for i in range(len(p2a)) if p2a[i] != p2b[i])
    return True, (
        f"The two-color coefficients of q^{d} are {p2a[d]} and {p2b[d]}, "
        "all three-color coefficients agree, and no allowed symmetry gives a listed pair."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
