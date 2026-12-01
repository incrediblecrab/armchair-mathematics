```python
import json
import time
from itertools import combinations


def verify(witness):
    """Check the emitted pair directly, using ordered differences and signed sets."""
    n = witness["n"]
    S = set(map(tuple, witness["S"]))
    U = set(map(tuple, witness["U"]))
    E = {tuple(int(i == j) for i in range(n)) for j in range(n)}
    if n < 3 or not U <= S or not E <= S:
        return False  # Containment of E certifies spanning for this search.

    layer = {}
    for v in S:
        if len(v) != n or any(type(x) is not int for x in v):
            return False
        indices = [i for i, x in enumerate(v) if x != 0]
        if not indices or v[indices[-1]] != 1:
            return False
        layer[v] = indices[-1]

    def star(A):
        return A | {tuple(-x for x in v) for v in A} | {(0,) * n}

    ss, us = star(S), star(U)
    twice_us = {tuple(2 * x for x in v) for v in us}
    not_level_one = False
    for v in S:
        for w in S:
            if layer[v] != layer[w]:
                continue
            d = tuple(v[i] - w[i] for i in range(n))
            if v in U and d not in us:
                return False
            if d not in ss:
                if d not in twice_us:
                    return False
                not_level_one = True

    # Every allowed M is injective, so |M(U*)| must equal |U*|.
    return not_level_one and len(us) > len(star(E))


def search():
    deadline = time.monotonic() + 880
    checked = 0

    def result(status, note, witness=None):
        return {
            "status": status,
            "checked": (
                f"First {checked} pairs with n=3, E <= S <= B, U <= S, "
                "|U| >= 4 and |S|-|U| >= 2, ordered by "
                "(|S|, sorted(S-E), |U|, sorted(U)) using lexicographic triples."
            ),
            "witness": witness,
            "note": note,
        }

    E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    extras = sorted(
        tuple(y + sign * x for x, y in zip(a, b))
        for a, b in combinations(E, 2)
        for sign in (-1, 1)
    )

    def last(v):
        return next(i for i in (2, 1, 0) if v[i] != 0)

    # Four marks obstruct injectivity into E*. A difference outside S*
    # needs two unmarked endpoints, so six is the cheapest support size.
    for k in range(3, len(extras) + 1):
        for added in combinations(extras, k):
            S = tuple(sorted(E + added))
            edges = []
            for a, b in combinations(S, 2):
                if last(a) == last(b):
                    d = tuple(x - y for x, y in zip(a, b))
                    if d[last(d)] < 0:
                        d = tuple(-x for x in d)
                    edges.append((a, b, d))
            outside = {d for _, _, d in edges}.difference(S)

            for m in range(4, len(S) - 1):
                for U in combinations(S, m):
                    if time.monotonic() >= deadline:
                        return result("none_found", "The wall-time budget expired.")
                    marked = set(U)
                    doubled = {tuple(2 * x for x in u) for u in U}
                    passes = bool(outside) and outside <= doubled and all(
                        d in marked or (a not in marked and b not in marked)
                        for a, b, d in edges
                    )
                    checked += 1
                    if passes:
                        witness = {"n": 3, "S": list(map(list, S)), "U": list(map(list, U))}
                        if not verify(witness):
                            return result("error", "The candidate failed direct verification.")
                        return result(
                            "counterexample",
                            "The verified level-two pair is not level one and has more "
                            "marked sign pairs than an invertible map can fit into three axes.",
                            witness,
                        )

    return result("none_found", "The stated search domain was exhausted.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
