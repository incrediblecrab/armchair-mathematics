```python
import sys
import time

START = time.monotonic()
SEARCH_END = START + 880
VERIFY_END = START + 890
sys.dont_write_bytecode = True

import json
from fractions import Fraction
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import gcd


# Strict reading: F is a supremum. Failure at y equal to the quadratic
# does not refute it. This search seeks only upper obstructions b < Q(a);
# at a = 1/4 no nonnegative b can pass that test.
#
# Replace each vertex of a verified graph by r independent twins. Order,
# minimum degree, and forbidden count through each edge scale by r. Copy
# each edge's certificate weight to its r^2 copies. Every allowed triangle
# still has nonnegative edge-weight sum, but total edge weight stays negative.
# A fractional decomposition would express that negative total as a
# nonnegative weighted sum of the allowed triangle sums. Thus every y >= b
# fails for arbitrarily large orders, giving F(a) <= b < Q(a).


class Deadline(Exception):
    pass


def poll(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def swapped(item, swap):
    u, v = swap
    return tuple(sorted(v if x == u else u if x == v else x for x in item))


def selections(cost, room, swaps, maximal):
    """Stream budget-feasible subsets; cost[item] lists (resource, charge)."""
    poll()
    pool = sorted(t for t, row in cost.items()
                  if all(w <= room[i] for i, w in row))
    bits = {t: 1 << (len(pool) - 1 - j) for j, t in enumerate(pool)}
    actions = []
    for t in pool:
        poll()
        actions.append(tuple(bits[swapped(t, p)] for p in swaps))
    chosen = []

    # Earlier items have higher bits. A lexicographically least member of
    # an orbit cannot have a sorted prefix made smaller by a swap: applying
    # that swap to the whole set would make the whole set smaller too.
    # Only O(k^2) individual swaps are stored, not the permutation group.
    def walk(start, mask, images):
        poll()
        if not maximal:
            yield tuple(chosen)
        has_extension = False
        for j in range(start, len(pool)):
            poll()
            t = pool[j]
            row = cost[t]
            if any(w > room[i] for i, w in row):
                continue
            has_extension = True
            new_mask = mask | bits[t]
            new_images = tuple(a | b for a, b in zip(images, actions[j]))
            if any(a > new_mask for a in new_images):
                continue
            for i, w in row:
                room[i] -= w
            chosen.append(t)
            yield from walk(j + 1, new_mask, new_images)
            chosen.pop()
            for i, w in row:
                room[i] += w

        if maximal and not has_extension:
            # An earlier skipped item may still fit, even at a DFS leaf.
            for j in range(start):
                poll()
                t = pool[j]
                if not (mask & bits[t]) and all(w <= room[i] for i, w in cost[t]):
                    return
            yield tuple(chosen)

    yield from walk(0, 0, (0,) * len(swaps))


BANDS = ((0, 0), (1, 8), (9, 20), (21, 35), (36, 56))


def cases():
    # Small template dimension first, then cheap forbidden-mask searches.
    # k=8 extends the suggested grid if the smaller cases finish in time.
    for k in range(4, 9):
        poll()
        pairs = tuple(combinations(range(k), 2))
        triples = tuple(combinations(range(k), 3))
        for low, high in BANDS:
            poll()
            if low > len(triples):
                break
            for n in range(k, 4 * k + 1):
                poll()
                limit = (n - 1) // 4
                for s in combinations_with_replacement(range(1, 5), k):
                    poll()
                    if sum(s) != n or s[-1] > limit or reduce(gcd, s) != 1:
                        continue  # Common multiples are equal blow-ups.
                    swaps = [p for p in pairs if s[p[0]] == s[p[1]]]
                    missing_cost = {(i, j): ((i, s[j]), (j, s[i]))
                                    for i, j in pairs}
                    for missing in selections(missing_cost, [limit - x for x in s],
                                              swaps, False):
                        poll()
                        absent = set(missing)
                        deficit = list(s)  # n - degree includes one's entire class.
                        for i, j in missing:
                            deficit[i] += s[j]
                            deficit[j] += s[i]
                        m = max(deficit)
                        # Strict inequality 3 B n < (n - 4m)(n + 2m).
                        cap = ((n - 4 * m) * (n + 2 * m) - 1) // (3 * n)
                        edges = [p for p in pairs if p not in absent]
                        idx = {p: i for i, p in enumerate(edges)}
                        cost = {}
                        h = 0
                        for i, j, z in triples:
                            poll()
                            if (i, j) in idx and (i, z) in idx and (j, z) in idx:
                                cost[i, j, z] = ((idx[i, j], s[z]),
                                                 (idx[i, z], s[j]),
                                                 (idx[j, z], s[i]))
                                h += max(s[i], s[j], s[z]) <= cap
                        if not low <= h <= high:
                            continue
                        autos = [p for p in swaps
                                 if all(swapped(e, p) in absent for e in missing)]
                        rhs = [s[i] * s[j] for i, j in edges]
                        # Feasibility for a maximal forbidden set implies it
                        # for every subset by assigning newly allowed types zero.
                        for banned in selections(cost, [cap] * len(edges), autos, True):
                            poll()
                            yield high, s, missing, edges, rhs, cost, banned


def separator(columns, rhs):
    """Return integral separating edge weights, or None for a feasible LP."""
    # A variable is TOTAL triangle weight of a type. Each incident edge
    # type receives that total and demands s[i]*s[j]. Conversely, spreading
    # the variable uniformly over its triangles gives unit coverage per edge.
    poll()
    q, m = len(columns), len(rhs)
    tab = [[0] * (q + m + 1) for _ in rhs]
    for j, col in enumerate(columns):
        poll()
        for i in col:
            tab[i][j] = 1
    basis = list(range(q, q + m))
    for i, b in enumerate(rhs):
        tab[i][q + i] = 1
        tab[i][-1] = b

    # Phase I minimizes the sum of artificial variables. The last row is
    # reduced costs followed by the negative objective. All rows share a
    # positive denominator d = |det(basis matrix)|; the pivot divisions are
    # exact by the determinant formula for changing one basis column.
    tab.append([-len(col) for col in columns] + [0] * m + [-sum(rhs)])
    d = 1
    while True:
        poll()
        obj = tab[-1]
        if obj[-1] == 0:
            return None
        enter = next((j for j in range(q + m) if obj[j] < 0), None)
        if enter is None:
            # Artificial reduced cost is 1 - pi[i]. Thus these weights
            # are -d*pi, nonnegative on allowed columns and negative on rhs.
            return [obj[q + i] - d for i in range(m)]

        leave = None
        for i in range(m):
            poll()
            r = tab[i]
            if r[enter] <= 0:
                continue
            if leave is None:
                leave = i
                continue
            v = tab[leave]
            diff = r[-1] * v[enter] - v[-1] * r[enter]
            if diff < 0 or (diff == 0 and basis[i] < basis[leave]):
                leave = i
        if leave is None:
            raise ArithmeticError("unbounded phase-I descent")
        pivot_row = tab[leave]
        p = pivot_row[enter]
        for i, r in enumerate(tab):
            poll()
            if i == leave:
                continue
            f = r[enter]
            if f:
                tab[i] = [(p * x - f * y) // d for x, y in zip(r, pivot_row)]
            elif p != d:
                tab[i] = [p * x // d for x in r]
        basis[leave] = enter  # Both entering and leaving ties use Bland's rule.
        d = p


def verify(w):
    """Independent check on actual vertices, edges and individual triangles."""
    def need(condition, message):
        if not condition:
            raise ValueError(message)

    poll(VERIFY_END)
    s = w["class_sizes"]
    k = len(s)
    need(4 <= k <= 8 and all(type(v) is int and 1 <= v <= 4 for v in s),
         "invalid independent-class sizes")
    labels = [i for i, size in enumerate(s) for _ in range(size)]
    n = len(labels)
    template = {}
    for i, j, weight in w["edges_with_weights"]:
        poll(VERIFY_END)
        need(type(i) is int and type(j) is int and 0 <= i < j < k
             and (i, j) not in template and type(weight) is int,
             "invalid weighted template edge")
        template[i, j] = weight
    forbidden = set()
    for i, j, z in w["forbidden_types"]:
        poll(VERIFY_END)
        need(0 <= i < j < z < k and (i, j, z) not in forbidden
             and all(e in template for e in ((i, j), (i, z), (j, z))),
             "invalid forbidden triangle type")
        forbidden.add((i, j, z))

    degree = [0] * n
    graph = {}
    total = 0
    for u, v in combinations(range(n), 2):
        poll(VERIFY_END)
        pair = (labels[u], labels[v])
        if pair in template:
            graph[u, v] = template[pair]
            total += graph[u, v]
            degree[u] += 1
            degree[v] += 1
    need(total < 0, "total concrete edge weight is not negative")
    counts = dict.fromkeys(graph, 0)
    for u, v, t in combinations(range(n), 3):
        poll(VERIFY_END)
        e, f, g = (u, v), (u, t), (v, t)
        if e not in graph or f not in graph or g not in graph:
            continue
        if (labels[u], labels[v], labels[t]) in forbidden:
            counts[e] += 1
            counts[f] += 1
            counts[g] += 1
        else:
            need(graph[e] + graph[f] + graph[g] >= 0,
                 "negative certificate sum on an allowed concrete triangle")
    a = 1 - Fraction(min(degree), n)
    b = Fraction(max(counts.values()), n)
    need(0 < a <= Fraction(1, 4) and 0 <= b <= 1, "outside the stated domain")
    need(b < (1 - 4 * a) * (1 + 2 * a) / 3, "not strictly below the frontier")
    return {"n": n, "a": str(a), "b": str(b), "total_edge_weight": total}


def main():
    status, witness = "none_found", None
    count, last, exhausted = 0, None, False
    try:
        for band, s, missing, edges, rhs, cost, banned in cases():
            poll()
            skip = set(banned)
            columns = [tuple(i for i, _ in row) for t, row in cost.items()
                       if t not in skip]
            weights = separator(columns, rhs)
            if weights is not None:
                candidate = {
                    "class_sizes": s,
                    "edges_with_weights": [(i, j, w) for (i, j), w in zip(edges, weights)],
                    "forbidden_types": banned,
                }
                candidate.update(verify(candidate))
                status, witness = "counterexample", candidate
            count += 1
            last = [len(s), band, sum(s), s, missing, banned]
            if witness is not None:
                note = "Equal blow-ups give arbitrarily large failures at b strictly below the proposed value at a."
                break
        else:
            exhausted = True
            note = "No strict upper obstruction was found in the searched family."
    except Deadline:
        note = "The wall-time budget expired without an independently verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    extent = "entire range" if exhausted else "inclusive prefix"
    checked = (
        f"{count} completed exact LPs, {extent} in lexicographic "
        "(k,H,n,s,missing_pairs,maximal_forbidden_types) order; k=4..8, "
        "s nondecreasing in 1..4 with gcd 1, n=sum(s), classes indexed from 0; "
        "0<a<1/4 and 3b<(1-4a)(1+2a); H is the least of 0,8,20,35,56 "
        "at least the number of individually admissible forbidden types; "
        "both sorted subset lists retain only prefixes not lex-decreased by "
        "a same-size vertex swap (preserving the missing pairs for the forbidden list); "
        "last completed key=" + json.dumps(last, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
