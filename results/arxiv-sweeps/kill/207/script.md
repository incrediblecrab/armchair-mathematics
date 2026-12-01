```python
import time

START = time.monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 885

import json
from fractions import Fraction


class Deadline(Exception):
    pass


def check(limit=SEARCH_END):
    if time.monotonic() >= limit:
        raise Deadline


# Counts of unlabelled free trees, used only to audit completed orders 2..18.
COUNTS = (1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
          7741, 19320, 48629, 123867)


def canonical_centroid(level, n):
    # A centroid has no branch larger than n/2. If there are two centroids,
    # compare the rooted level words of the two halves. Equal words mean
    # that exchanging the centroids gives the same rooted isomorphism class.
    start = 1
    while start < n:
        check()
        end = level.index(1, start + 1)  # level[n] is a sentinel
        twice_size = 2 * (end - start)
        if twice_size > n:
            return False
        if twice_size == n:
            child_half = [d - 1 for d in level[start:end]]
            root_half = level[:start] + level[end:n]
            return child_half <= root_half
        start = end
    return True


def free_trees(n):
    # Beyer-He detniemi rooted-tree successor: preorder depth words with
    # sibling subtrees in decreasing lexicographic order. Start at the path;
    # copy the indicated block periodically to obtain the next smaller word.
    # Filtering at centroids leaves exactly one rooting per free tree.
    level = list(range(n)) + [1]
    while True:
        check()
        if canonical_centroid(level, n):
            yield level[:n]

        pos = n - 1
        while level[pos] == 1:
            check()
            pos -= 1
        if pos == 0:
            return
        src = pos - 1
        while level[src] != level[pos] - 1:
            check()
            src -= 1
        period = pos - src
        for i in range(pos, n):
            check()
            level[i] = level[i - period]


def parents(level):
    n = len(level)
    ancestor = [0] * n
    parent = [0] * n
    for i in range(1, n):
        check()
        d = level[i]
        parent[i] = ancestor[d - 1]
        ancestor[d] = i
    return parent


def tree_ht(parent):
    n = len(parent)
    size = [1] * n
    distance_sum = 0
    for i in range(n - 1, 0, -1):
        check()
        s = size[i]
        distance_sum += s * (n - s)  # pairs whose path crosses this edge
        size[parent[i]] += s

    # Entering a child of subtree size s costs 2(n-s)-1; leaving costs 2s-1.
    # Thus h(u,v) = (n-1)*dist(u,v) + potential[v] - potential[u].
    # Taking the larger direction adds the absolute potential difference.
    potential = [0] * n
    for i in range(1, n):
        check()
        potential[i] = potential[parent[i]] + n - 2 * size[i]

    potential.sort()
    total = (n - 1) * distance_sum
    for i, value in enumerate(potential):
        check()
        # In sorted order this value is the upper endpoint i times and
        # the lower endpoint n-1-i times, counting each unordered pair once.
        total += (2 * i + 1 - n) * value
    return total


def direct_ht(n, edges):
    """Independent verifier on 1-based edge lists; no subtree-cost formula."""
    check(VERIFY_END)
    if type(n) is not int or n < 2 or len(edges) != n - 1:
        raise ValueError("invalid tree order or edge count")
    adj = [set() for _ in range(n)]
    for a, b in edges:
        check(VERIFY_END)
        if not (type(a) is int and type(b) is int and
                1 <= a <= n and 1 <= b <= n and a != b):
            raise ValueError("invalid edge endpoints")
        u, v = a - 1, b - 1
        if v in adj[u]:
            raise ValueError("duplicate undirected edge")
        adj[u].add(v)
        adj[v].add(u)

    seen, todo = {0}, [0]
    while todo:
        check(VERIFY_END)
        new = adj[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    if len(seen) != n:
        raise ValueError("disconnected graph")
    # A connected simple undirected graph with n-1 edges is acyclic.

    hits = []
    zero, one = Fraction(0), Fraction(1)
    for target in range(n):
        check(VERIFY_END)
        # First-step equations: h[target]=0 and, elsewhere,
        # deg(u)*h[u] - sum(h[v] for v adjacent to u) = deg(u).
        mat = [[zero] * (n + 1) for _ in range(n)]
        for u, neighbors in enumerate(adj):
            check(VERIFY_END)
            if u == target:
                mat[u][u] = one
                continue
            mat[u][u] = mat[u][-1] = Fraction(len(neighbors))
            for v in neighbors:
                check(VERIFY_END)
                mat[u][v] = -one

        for c in range(n):
            check(VERIFY_END)
            pivot = next((r for r in range(c, n) if mat[r][c]), None)
            if pivot is None:
                raise ArithmeticError("singular first-step system")
            mat[c], mat[pivot] = mat[pivot], mat[c]
            divisor = mat[c][c]
            mat[c] = [x / divisor for x in mat[c]]
            for r, row in enumerate(mat):
                check(VERIFY_END)
                factor = row[c]
                if r != c and factor:
                    mat[r] = [x - factor * y for x, y in zip(row, mat[c])]
        hits.append([row[-1] for row in mat])  # indexed by target, then start

    total = zero
    for u in range(n):
        check(VERIFY_END)
        for v in range(u):
            check(VERIFY_END)
            total += max(hits[v][u], hits[u][v])
    return total


def search():
    completed, completed_count, prefix = 1, 0, 0
    verifying = False

    def report(status, note, witness=None):
        ranges = []
        if completed >= 2:
            ranges.append(f"all tree isomorphism classes for 2 <= n <= "
                          f"{completed} ({completed_count} classes)")
        if prefix:
            ranges.append(f"first {prefix} classes at n={completed + 1} in "
                          "descending lexicographic order of the canonical "
                          "centroid-rooted preorder depth words used here")
        return {"status": status, "checked": "; ".join(ranges) or "no classes",
                "witness": witness, "note": note}

    try:
        for n, expected in enumerate(COUNTS, start=2):
            check()
            path_value = tree_ht(parents(range(n)))
            for level in free_trees(n):
                check()
                parent = parents(level)
                value = tree_ht(parent)
                # Strict reading: maximality only; a non-path tie is allowed.
                if value > path_value:
                    verifying = True
                    edges = [(parent[i] + 1, i + 1) for i in range(1, n)]
                    path_edges = [(i, i + 1) for i in range(1, n)]
                    actual = direct_ht(n, edges)
                    bound = direct_ht(n, path_edges)
                    if actual != value or bound != path_value or actual <= bound:
                        raise ArithmeticError("independent verification disagreed")
                    prefix += 1
                    return report(
                        "counterexample",
                        "Exact first-step equations confirm the strict violation.",
                        {"n": n, "edges": edges, "HT_T": value,
                         "HT_P_n": path_value, "difference": value - path_value})
                prefix += 1

            if prefix != expected:
                raise ArithmeticError(f"generated {prefix} classes at n={n}, "
                                      f"expected {expected}")
            completed, completed_count, prefix = n, completed_count + prefix, 0

        return report("none_found", "No tree in the checked range exceeds its path.")
    except Deadline:
        if verifying:
            return report("error", "Independent verification exceeded its time budget.")
        return report("none_found", "The search reached its time budget without a strict violation.")
    except Exception as exc:
        return report("error", f"Search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
