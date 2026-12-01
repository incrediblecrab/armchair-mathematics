```python
import time

DEADLINE = time.monotonic() + 870  # Wall clock only; all mathematical tests are exact.

import json
from itertools import combinations, permutations


class DeadlineReached(Exception):
    pass


def timed(iterable):
    for item in iterable:
        if time.monotonic() >= DEADLINE:
            raise DeadlineReached
        yield item


def connected(n, edges):
    reached = {1}
    for _ in timed(range(n - 1)):
        before = len(reached)
        for u, v in timed(edges):
            if u in reached or v in reached:
                reached.update((u, v))
        if len(reached) == before:
            break
    return len(reached) == n


def first_pass(n, edges):
    # Literal reading: E need not be a basis, and containment includes equality.
    # These cheaper orders are outside the reported six-vertex prism result.
    r = 2 * n - 3
    # At n=2,3 the required rank equals the ground size, forbidding any circuit.
    # At n=4 the entire ground must be a circuit, forbidding any proper circuit.
    # Since E itself is declared a circuit, only the full K4 can survive.
    if len(edges) != r + 1:
        return False

    # All relabelings now equal E. Check that every one-edge deletion is sparse
    # by counting induced edges on each vertex subset of size at least two.
    # This implies sparsity for every proper edge subset, while E violates it.
    for omit in timed(edges):
        for k in timed(range(2, n + 1)):
            for vertices in timed(combinations(range(1, n + 1), k)):
                count = sum(
                    (u, v) != omit and u in vertices and v in vertices
                    for u, v in timed(edges)
                )
                if count > 2 * k - 3:
                    return False
    # The sole prescribed circuit is E. The rows [I_r; ones] have precisely
    # this circuit: after omitting unit row j, the ones row supplies pivot j.
    return True


def rational_rank(rows):
    pivots = {}
    for row in timed(rows):
        v = list(row)
        for j in timed(range(len(v))):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            b = pivots[j]
            d, a = b[j], v[j]
            v = [d * x - a * y for x, y in timed(zip(v, b))]
    return len(pivots)


def verify(w):
    n = w["n"]
    if not 2 <= n <= 4 or w["field"] != "Q":
        return False
    # Every order in this search is strictly too small for K_{3,3}.
    vertices = tuple(range(1, n + 1))
    ground = frozenset(combinations(vertices, 2))
    edges = frozenset(tuple(e) for e in timed(w["edges"]))
    labels = tuple(tuple(e) for e in timed(w["row_edges"]))
    if len(edges) != len(w["edges"]) or not edges <= ground:
        return False
    if len(labels) != len(ground) or frozenset(labels) != ground:
        return False

    # Independent connectivity check: every nontrivial cut is crossed.
    for k in timed(range(1, n)):
        for side in timed(combinations(vertices, k)):
            if not any((u in side) != (v in side) for u, v in timed(edges)):
                return False

    matrix = w["matrix"]
    if len(matrix) != len(labels):
        return False
    for row in timed(matrix):
        if len(row) != len(matrix[0]) or any(type(x) is not int for x in timed(row)):
            return False
    if rational_rank(matrix) != 2 * n - 3:
        return False
    by_edge = dict(zip(labels, matrix))

    def row_independent(s):
        return rational_rank(by_edge[e] for e in s) == len(s)

    def rigidity_independent(s):
        for k in timed(range(1, len(s) + 1)):
            for f in timed(combinations(s, k)):
                endpoints = {v for edge in timed(f) for v in edge}
                if len(f) > 2 * len(endpoints) - 3:
                    return False
        return True

    def circuit(s, independent):
        return not independent(s) and all(independent(s - {e}) for e in timed(s))

    def prescribed_circuit(s):
        for p in timed(permutations(vertices)):
            copy = frozenset(
                tuple(sorted((p[u - 1], p[v - 1]))) for u, v in timed(edges)
            )
            if copy <= s:
                # All copies have equal size, so a proper containment also
                # rules out equality with any later copy.
                return copy == s
        return circuit(s, rigidity_independent)

    for four in timed(combinations(vertices, 4)):
        if not circuit(frozenset(combinations(four, 2)), row_independent):
            return False

    # Equality on every subset establishes that the prescribed family really
    # is the circuit family of the exhibited characteristic-zero row matroid.
    for k in timed(range(len(labels) + 1)):
        for subset in timed(combinations(labels, k)):
            s = frozenset(subset)
            if prescribed_circuit(s) != circuit(s, row_independent):
                return False
    return True


def search():
    done = 0

    def result(status, note, witness=None):
        return {
            "status": status,
            "checked": (
                f"The first {done} connected simple labeled graphs on 1,...,n "
                "for 2 <= n <= 4, ordered by n, edge count, then lexicographic "
                "order of the sorted edge list."
            ),
            "witness": witness,
            "note": note,
        }

    try:
        for n in timed(range(2, 5)):
            ground = tuple(combinations(range(1, n + 1), 2))
            for m in timed(range(n - 1, len(ground) + 1)):
                for edges in timed(combinations(ground, m)):
                    if not connected(n, edges):
                        continue
                    if first_pass(n, edges):
                        r = 2 * n - 3
                        witness = {
                            "n": n,
                            "edges": edges,
                            "field": "Q",
                            "row_edges": ground,
                            "matrix": [
                                [int(i == j) for j in timed(range(r))]
                                for i in timed(range(r))
                            ] + [[1] * r],
                        }
                        if not verify(witness):
                            return result("error", "Independent verification rejected the candidate.")
                        done += 1
                        return result(
                            "counterexample",
                            "K4 is already a rigidity circuit, so the construction leaves its rationally represented matroid unchanged.",
                            witness,
                        )
                    done += 1
    except DeadlineReached:
        return result("none_found", "The wall-clock cutoff was reached before another case was completed.")
    return result("none_found", "The stated range was exhausted without a verified counterexample.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
