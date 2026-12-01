```python
import json
from itertools import combinations, product

WITNESS = """{
  "n": 3,
  "S": [[-1, 0, 1], [-1, 1, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [1, 0, 1]],
  "U": [[-1, 1, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0]]
}"""


def star(A, n):
    return A | {tuple(-x for x in v) for v in A} | {(0,) * n}


def det(rows):
    if not rows:
        return 1
    return sum(
        (-1)**j * x * det([r[:j] + r[j + 1:] for r in rows[1:]])
        for j, x in enumerate(rows[0]) if x
    )


def has_embedding(basis, Sstar, Ustar, Bstar, Estar):
    n = len(basis)
    denominator = det(basis)
    candidates = [[] for _ in range(n)]

    # Each row of M takes values in {-1, 0, 1} on the basis from S.
    # Those values determine the row uniquely by Cramer's rule.
    for values in product((-1, 0, 1), repeat=n):
        numerators = [
            det([v[:j] + (y,) + v[j + 1:] for v, y in zip(basis, values)])
            for j in range(n)
        ]
        if any(x % denominator for x in numerators):
            continue
        row = tuple(x // denominator for x in numerators)
        i = next((j for j, x in enumerate(row) if x), None)
        if i is not None and abs(row[i]) == 1:
            candidates[i].append(row)

    for M in product(*candidates):
        images = {
            v: tuple(sum(a * x for a, x in zip(row, v)) for row in M)
            for v in Sstar
        }
        if all(w in Bstar for w in images.values()) and all(images[u] in Estar for u in Ustar):
            return True
    return False


def check(data):
    n = data["n"]
    if type(n) is not int or n < 3:
        return False, "The dimension is not an integer at least three."
    for v in data["S"] + data["U"]:
        if len(v) != n or any(type(x) is not int for x in v):
            return False, "A witness vector is not in the specified integer lattice."

    S, U = (set(map(tuple, data[key])) for key in ("S", "U"))
    if not U <= S:
        return False, "The marked set is not a subset of S."

    layer = {}
    for v in S:
        i = next((j for j in reversed(range(n)) if v[j]), None)
        if i is None or v[i] != 1:
            return False, "A vector in S lacks a last nonzero coordinate equal to one."
        layer[v] = i

    basis = next((b for b in combinations(sorted(S), n) if det(b)), None)
    if basis is None:
        return False, "The set S does not span the ambient space."

    Sstar, Ustar = star(S, n), star(U, n)
    allowed = Sstar | {tuple(2 * x for x in u) for u in Ustar}
    level_one = True
    for v, w in product(S, repeat=2):
        if layer[v] != layer[w]:
            continue
        d = tuple(x - y for x, y in zip(v, w))
        if d not in allowed or (v in U and d not in Ustar):
            return False, f"The ordered pair {v}, {w} violates a level-two difference condition."
        if d not in Sstar:
            level_one = False
    if level_one:
        return False, "Every same-layer difference belongs to S*."

    E = [tuple(int(k == j) for k in range(n)) for j in range(n)]
    B = set(E)
    for i, j in combinations(range(n), 2):
        for sign in (-1, 1):
            B.add(tuple(y + sign * x for x, y in zip(E[i], E[j])))
    Estar, Bstar = star(set(E), n), star(B, n)

    # Every permitted matrix has determinant +1 or -1, so it is injective.
    if len(Ustar) > len(Estar):
        return True, (
            f"The pair is level two but not level one, and no injective matrix can "
            f"send the {len(Ustar)} elements of U* into the {len(Estar)} elements of E*."
        )
    if has_embedding(basis, Sstar, Ustar, Bstar, Estar):
        return False, "An admissible upper triangular integer matrix satisfies both inclusions."
    return True, "The pair is level two but not level one, and no admissible matrix satisfies both inclusions."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
