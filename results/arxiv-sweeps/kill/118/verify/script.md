```python
import json
from itertools import combinations, permutations

WITNESS = '''{"n": 2, "r": 0, "sole_matroid": {"bases": [[]], "circuits": [[1], [2]]}, "labelled": {"matroids": 1, "basis_sum": 1, "circuit_sum": 2}, "up_to_permutation": {"matroids": 1, "basis_sum": 1, "circuit_sum": 2}}'''


def powerset(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def satisfies_exchange(bases):
    return all(
        any(((a - {x}) | {y}) in bases for y in b - a)
        for a in bases for b in bases for x in a - b
    )


def circuits(bases, subsets):
    dependent = {s for s in subsets if not any(s <= b for b in bases)}
    # Dependence is upward closed, so testing single deletions proves minimality.
    return frozenset(s for s in dependent
                     if all((s - {x}) not in dependent for x in s))


def orbit_key(bases, ground):
    return min(
        tuple(sorted(tuple(sorted(p[x - 1] for x in b)) for b in bases))
        for p in permutations(ground)
    )


def totals(matroids):
    return {
        "matroids": len(matroids),
        "basis_sum": sum(len(b) for b, c in matroids),
        "circuit_sum": sum(len(c) for b, c in matroids),
    }


def check(w):
    n, r = w["n"], w["r"]
    if type(n) is not int or type(r) is not int or not 0 <= r <= n:
        return False, "The claimed rank and size do not define a conjecture instance."

    ground = tuple(range(1, n + 1))
    subsets = [frozenset(s) for s in powerset(ground)]
    candidates = [s for s in subsets if len(s) == r]
    labelled, representatives = [], {}
    for family in powerset(candidates):
        bases = frozenset(family)
        if bases and satisfies_exchange(bases):
            matroid = (bases, circuits(bases, subsets))
            labelled.append(matroid)
            representatives.setdefault(orbit_key(bases, ground), matroid)

    sole = w["sole_matroid"]
    claimed = tuple(frozenset(map(frozenset, sole[k])) for k in ("bases", "circuits"))
    if labelled != [claimed]:
        return False, "Enumeration does not confirm the claimed sole matroid and its circuits."

    counts = {
        "labelled": totals(labelled),
        "up_to_permutation": totals(representatives.values()),
    }
    if any(t != w[k] for k, t in counts.items()):
        return False, "The recomputed matroid counts or sums disagree with the witness."
    if not all(t["basis_sum"] < t["circuit_sum"] for t in counts.values()):
        return False, "The witness does not give a strict circuit surplus under both conventions."

    t = counts["labelled"]
    return True, (f"For n={n} and r={r}, both conventions give a basis sum of "
                  f"{t['basis_sum']} and a circuit sum of {t['circuit_sum']}.")


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
