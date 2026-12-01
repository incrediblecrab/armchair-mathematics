```python
import sys
import time

START = time.monotonic()
SEARCH_END = START + 860
VERIFY_END = START + 890
sys.dont_write_bytecode = True

import json
from itertools import combinations, permutations
from math import comb, factorial

MAX_N = 9
MIN_K = 4
MAX_COMPLEMENT_DEGREE = MAX_N - 1 - MIN_K
POP = tuple(bin(i).count("1") for i in range(1 << MAX_N))


class Deadline(Exception):
    pass


def check_time(limit=SEARCH_END):
    if time.monotonic() >= limit:
        raise Deadline


def canonical_code(graph):
    """An isomorphism-invariant upper-triangle bit string, stored as an int."""
    by_degree = {}
    for v, neighbors in enumerate(graph):
        d = POP[neighbors]
        by_degree[d] = by_degree.get(d, 0) | (1 << v)

    def encode(cells, left):
        if left <= 1:
            return 0
        check_time()
        shift = (left - 1) * (left - 2) // 2
        best = -1
        choices = cells[0]
        seen_open, seen_closed = set(), set()
        while choices:
            bit = choices & -choices
            choices ^= bit
            neighbors = graph[bit.bit_length() - 1]

            # Swapping twins fixes every other vertex.
            if neighbors in seen_open or (neighbors | bit) in seen_closed:
                continue
            seen_open.add(neighbors)
            seen_closed.add(neighbors | bit)

            # Within each cell, put neighbors first to maximize this row
            # without changing any earlier row. Branch on ties recursively.
            row = 0
            refined = []
            for cell in cells:
                rest = cell & ~bit
                yes = rest & neighbors
                no = rest ^ yes
                if yes:
                    width = POP[yes]
                    row = (row << width) | ((1 << width) - 1)
                    refined.append(yes)
                if no:
                    row <<= POP[no]
                    refined.append(no)
            if row >= (best >> shift):
                best = max(best, (row << shift) | encode(refined, left - 1))
        return best

    return encode([by_degree[d] for d in sorted(by_degree)], len(graph))


def grow_complements(parents):
    # Deleting a maximum-degree vertex gives a parent in the preceding
    # order. Try every inverse extension in which the new vertex is maximum.
    children = {}
    for parent in parents.values():
        check_time()
        m = len(parent)
        degrees = [POP[a] for a in parent]
        for d in range(max(degrees, default=0), min(m, MAX_COMPLEMENT_DEGREE) + 1):
            eligible = [v for v in range(m) if degrees[v] < d]
            for neighbors in combinations(eligible, d):
                rows = list(parent)
                new_row = 0
                for v in neighbors:
                    rows[v] |= 1 << m
                    new_row |= 1 << v
                rows.append(new_row)
                child = tuple(rows)
                children.setdefault(canonical_code(child), child)
    return children


def colorable(graph, k, omit=-1):
    order = [v for v in range(len(graph)) if v != omit]
    if len(order) <= k:
        return True
    order.sort(key=lambda v: POP[graph[v]], reverse=True)
    classes = [0] * k

    def assign(i):
        if i == len(order):
            return True
        v = order[i]
        for c, members in enumerate(classes):
            if graph[v] & members:
                continue
            classes[c] = members | (1 << v)
            ok = assign(i + 1)
            classes[c] = members
            if ok:
                return True
            if not members:
                break  # All unused colors are interchangeable.
        return False

    check_time()
    return assign(0)


def cycle_histogram(graph):
    n = len(graph)
    hist = [0] * (n + 1)
    for start in range(n):
        check_time()
        root = 1 << start
        higher = (1 << n) - (1 << (start + 1))

        def walk(v, free, second, length):
            if second < v and graph[v] & root:
                hist[length] += 1
            choices = graph[v] & free
            while choices:
                bit = choices & -choices
                choices ^= bit
                walk(bit.bit_length() - 1, free ^ bit, second, length + 1)

        seconds = graph[start] & higher
        while seconds:
            bit = seconds & -seconds
            seconds ^= bit
            v = bit.bit_length() - 1
            walk(v, higher ^ bit, v, 2)
    return hist


def verify(w):
    # Rebuild solely from the proposed witness, without the search bitsets.
    n, k, r = w["n"], w["k"], w["r"]
    if not (MIN_K <= k < n <= MAX_N and 3 <= r < k):
        raise ValueError("invalid witness parameters")
    adjacent = [[False] * n for _ in range(n)]
    for u, v in w["edges"]:
        if not (0 <= u < v < n) or adjacent[u][v]:
            raise ValueError("invalid witness edge list")
        adjacent[u][v] = adjacent[v][u] = True

    # Try all labeled colors in vertex-label order, pruning only conflicts.
    labels = [-1] * n

    def has_coloring(v):
        check_time(VERIFY_END)
        if v == n:
            return True
        for c in range(k):
            if all(not adjacent[u][v] or labels[u] != c for u in range(v)):
                labels[v] = c
                if has_coloring(v + 1):
                    return True
        return False

    if has_coloring(0):
        raise ValueError("independent search found a proper coloring")

    count = 0
    for length in range(r, n + 1, k):
        ordered = 0
        for i, path in enumerate(permutations(range(n), length)):
            if i % 1024 == 0:
                check_time(VERIFY_END)
            if all(adjacent[path[j - 1]][path[j]] for j in range(length)):
                ordered += 1
        cycles, remainder = divmod(ordered, 2 * length)
        if remainder:
            raise ArithmeticError("ordered cycle count is not divisible by orbit size")
        count += cycles

    bound = comb(k + 1, r) * factorial(r - 1) // 2
    if count != w["count"] or bound != w["bound"] or not count < bound:
        raise ValueError("independent cycle comparison did not confirm the witness")


def search():
    last_pair = active = checked_r = None
    finished = total = code = 0
    verifying = False

    def result(status, note, witness=None):
        if last_pair == (MAX_N, MIN_K):
            checked = "All simple graphs on 5..9 vertices, 4<=k<n and 3<=r<k"
        elif last_pair is None:
            checked = "No complete (n,k) pair"
        else:
            checked = (
                "All simple graphs and all 3<=r<k for the prefix of pairs "
                "5<=n<=9, 4<=k<n, ordered by increasing n then decreasing k, "
                f"through {last_pair} inclusive"
            )
        if active is not None:
            n, k = active
            checked += (
                f"; at n={n}, k={k}, all minimum-degree <{k} graphs by deletion "
                f"and the first {finished}/{total} remaining isomorphism classes "
                "by increasing canonical complement code, for all 3<=r<k"
            )
            if checked_r is not None:
                checked += f"; additionally code {code} for 3<=r<={checked_r}"
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        graphs = {0: ()}
        for n in range(1, MAX_N + 1):
            graphs = grow_complements(graphs)
            if n <= MIN_K:
                continue
            ordered = sorted(
                (key, max(POP[row] for row in h), h) for key, h in graphs.items()
            )
            full = (1 << n) - 1
            for k in range(n - 1, MIN_K - 1, -1):
                # If deg(v)<k, any k-coloring of G-v extends to G. More
                # generally, if any G-v is non-k-colorable, the smaller order
                # already supplies the bound: all its cycles persist in G.
                # Thus only minimum degree >=k (complement degree <=n-1-k)
                # can require counting. This also covers disconnected graphs.
                cases = [(key, h) for key, d, h in ordered if d <= n - 1 - k]
                active = (n, k)
                finished, total = 0, len(cases)
                for code, h in cases:
                    check_time()
                    graph = tuple(full ^ (1 << v) ^ row for v, row in enumerate(h))
                    if not colorable(graph, k) and all(
                        colorable(graph, k, omit=v) for v in range(n)
                    ):
                        hist = cycle_histogram(graph)
                        for r in range(3, k):
                            count = sum(hist[r::k])
                            bound = factorial(k + 1) // (2 * r * factorial(k + 1 - r))
                            if count < bound:
                                witness = {
                                    "n": n,
                                    "edges": [
                                        [u, v] for u, v in combinations(range(n), 2)
                                        if graph[u] & (1 << v)
                                    ],
                                    "k": k, "r": r, "count": count, "bound": bound,
                                }
                                verifying = True
                                verify(witness)
                                checked_r = r
                                return result(
                                    "counterexample",
                                    "Independent coloring and ordered-cycle searches confirmed the witness.",
                                    witness,
                                )
                            checked_r = r
                    finished += 1
                    checked_r = None
                last_pair, active = active, None
        return result("none_found", "No graph in the stated range violates the bound.")
    except Deadline:
        if verifying:
            return result("error", "Independent verification did not finish before its deadline.")
        return result("none_found", "The search stopped at its time limit without a verified counterexample.")
    except Exception as exc:
        return result("error", f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
