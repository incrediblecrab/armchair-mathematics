```python
"""Exact search on reflected paths of 8 and 10 cells, cheapest graph orders first."""

import json
from collections import namedtuple
from fractions import Fraction as Q
from functools import lru_cache
from time import monotonic

START = monotonic()
SEARCH_END = START + 840
VERIFY_END = START + 880

Cell = namedtuple("Cell", "kind degree h within_s2")


@lru_cache(maxsize=None)
def cell_choices(s, t):
    # On zero-sum vectors in this cell, the Laplacian is t*I + L_cell.
    # Its inverse, extended by zero on constants, has constant diagonal h.
    def flat(kind, internal_degree, nonconstant_eigenvalue):
        b = t + nonconstant_eigenvalue
        return Cell(kind, t + internal_degree, Q(s - 1, s * b),
                    Q(4 * (s - 1), b * b))

    choices = [flat("I", 0, 0)]
    if s >= 2:  # K1 = I1
        choices.append(flat("K", s - 1, s))
    if s >= 4:  # C3 = K3
        # The recurrence gives (t*I + L_cycle)*w = den*e_0.
        q = [0, 1]
        for _ in range(2, s + 1):
            q.append((t + 2) * q[-1] - q[-2])
        w = [q[j] + q[s - j] for j in range(s)]
        den = (t + 2) * w[0] - 2 * w[1]
        h = Q(w[0], den) - Q(1, s * t)
        within_s2 = Q(4 * sum((w[0] - x) ** 2 for x in w), den * den)
        choices.append(Cell("C", t + 2, h, within_s2))
    return tuple(choices)


def half_sizes(length, total):
    """Bounded compositions of total, in lexicographic order."""
    if length == 0:
        if total == 0:
            yield ()
        return
    lo = max(1, total - 10 * (length - 1))
    hi = min(10, total - (length - 1))
    for a in range(lo, hi + 1):
        for tail in half_sizes(length - 1, total - a):
            yield (a,) + tail


def resistance_regular_choices(s):
    """Return the number of assignments covered and all resistance-regular ones.

    On cell-constant potentials, consecutive cells have conductance s_i*s_{i+1}.
    Let D_ij be the sum of reciprocal conductances along the path from i to j.
    Splitting a unit injection into cell-constant and cell-zero-sum parts gives
    r = D_ij + h_i + h_j between distinct cells. Within cell i the mean of r
    is 2*h_i, since the zero-sum inverse has row sums zero. Thus this same
    expression gives the mean for every cell pair, including i=j.

    For P vertices to the left of a cut (including its left endpoint cell),
    the right resistance row sum minus the left one is exactly
        n*(h_right - h_left) + (2*P - n)/(s_left*s_right).
    Reflection makes the central cut automatic and duplicates all other cuts.
    """
    half_order = sum(s)
    choices = []
    count = 1
    for i, size in enumerate(s):
        left = s[i - 1] if i else 0
        right = s[i + 1] if i + 1 < len(s) else size
        opts = cell_choices(size, left + right)
        choices.append(opts)
        count *= len(opts)

    paths = [(c,) for c in choices[0]]
    prefix = 0
    for i in range(1, len(s)):
        prefix += s[i - 1]
        delta = Q(half_order - prefix, half_order * s[i - 1] * s[i])
        extensions = []
        for path in paths:
            required = path[-1].h + delta
            extensions.extend(path + (c,) for c in choices[i] if c.h == required)
        paths = extensions
        if not paths:
            break
    return count, paths


def violating_pair(s, half):
    sizes = s + s[::-1]
    cells = half + half[::-1]
    position = [Q(0)]
    for a, b in zip(sizes, sizes[1:]):
        position.append(position[-1] + Q(1, a * b))

    # Each cell is vertex-transitive, and its reflection has the same moments.
    moments = []
    for i, c in enumerate(half):
        moment = c.within_s2
        for j, other in enumerate(cells):
            if i != j:
                r = abs(position[i] - position[j]) + c.h + other.h
                moment += sizes[j] * r * r
        moments.append(moment)

    for i, a in enumerate(half):
        for j, b in enumerate(half):
            if a.degree < b.degree and moments[i] >= moments[j]:
                return i, j, moments[i], moments[j]
    return None


def verify(s, half_kinds, i, j, predicted_u, predicted_v):
    """Rebuild the simple graph and invert its full Laplacian shift independently."""
    def check_time():
        if monotonic() >= VERIFY_END:
            raise TimeoutError("direct verification exceeded its time budget")

    check_time()
    sizes = s + s[::-1]
    kinds = half_kinds + half_kinds[::-1]
    owner = [p for p, size in enumerate(sizes) for _ in range(size)]
    n = len(owner)
    u, v = sum(sizes[:i]), sum(sizes[:j])
    adj = [set() for _ in range(n)]
    edges = []
    for x, p in enumerate(owner):
        for y in range(x + 1, n):
            q = owner[y]
            if q == p + 1 or (q == p and (
                kinds[p] == "K" or
                (kinds[p] == "C" and y - x in (1, sizes[p] - 1))
            )):
                adj[x].add(y)
                adj[y].add(x)
                edges.append([x, y])

    degree = [len(neighbors) for neighbors in adj]
    # Invert A = n*L + J by rational Gauss-Jordan elimination.
    # A is positive definite, so its successive pivots are positive.
    aug = [
        [Q(1 + n * (degree[x] if x == y else -int(y in adj[x])))
         for y in range(n)] + [Q(int(x == y)) for y in range(n)]
        for x in range(n)
    ]
    for k in range(n):
        check_time()
        pivot = aug[k][k]
        if pivot <= 0:
            raise ArithmeticError("nonpositive pivot in full Laplacian shift")
        unit = [z / pivot for z in aug[k][k:]]
        aug[k][k:] = unit
        for x, row in enumerate(aug):
            if x != k and row[k]:
                check_time()
                factor = row[k]
                row[k:] = [a - factor * b for a, b in zip(row[k:], unit)]

    # B = (L + J/n)^(-1) - J/n = n*A^(-1) - J/n.
    offset = Q(1, n)
    B = [[n * z - offset for z in row[n:]] for row in aug]
    diag = [B[x][x] for x in range(n)]
    common_sum = None
    s2 = {}
    for x in range(n):
        check_time()
        r = [diag[x] + diag[y] - 2 * B[x][y] for y in range(n)]
        row_sum = sum(r)
        if common_sum is None:
            common_sum = row_sum
        elif row_sum != common_sum:
            raise ArithmeticError("direct resistance row sums disagree")
        if x == u or x == v:
            s2[x] = sum(z * z for z in r)

    if (s2[u], s2[v]) != (predicted_u, predicted_v):
        raise ArithmeticError("direct second moments disagree with the search")
    if not (degree[u] < degree[v] and s2[u] >= s2[v]):
        raise ArithmeticError("direct computation does not refute strictness")
    return {
        "n": n, "index_base": 0, "edges": edges, "u": u, "v": v,
        "degree_u": degree[u], "degree_v": degree[v],
        "common_resistance_sum": str(common_sum),
        "S2_u": str(s2[u]), "S2_v": str(s2[v]),
    }


def main():
    tuples = assignments = rr = unequal = 0
    last = None

    def result(status, note, witness=None):
        checked = (
            "Reflected paths of 8 or 10 cells, complete joins between consecutive "
            "cells only, left-half sizes 1..10, each cell independent, clique, or "
            "cycle (K1=I1 and C3=K3 counted once; cycles require size >=3); "
            "all type assignments in the completed prefix ordered by "
            f"(vertex count, path length in cells, lexicographic left-half sizes), "
            f"last inclusive key {last}: {tuples} size tuples, {assignments} type "
            f"assignments, {rr} resistance-regular, {unequal} of those with unequal degrees"
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for half_order in range(4, 51):
            for length in (4, 5):
                for s in half_sizes(length, half_order):
                    if monotonic() >= SEARCH_END:
                        return result("none_found", "The search stopped at the time cutoff.")
                    count, survivors = resistance_regular_choices(s)
                    irregular_count = 0
                    candidate = None
                    for half in survivors:
                        if all(c.degree == half[0].degree for c in half):
                            continue
                        irregular_count += 1
                        pair = violating_pair(s, half)
                        if pair is not None and candidate is None:
                            candidate = (tuple(c.kind for c in half),) + pair

                    witness = None if candidate is None else verify(s, *candidate)
                    tuples += 1
                    assignments += count
                    rr += len(survivors)
                    unequal += irregular_count
                    last = (2 * half_order, 2 * length, s)
                    if witness is not None:
                        return result("counterexample",
                                      "Full exact inversion independently confirms the counterexample.",
                                      witness)

        if tuples != 10**4 + 10**5 or assignments != 26**4 + 26**5:
            raise ArithmeticError("enumeration totals do not match the family size")
        return result("none_found", "Neither complete path family contained a counterexample.")
    except Exception as exc:
        return result("error", f"The computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":"), allow_nan=False))
```
