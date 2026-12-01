```python
import json
import time
from itertools import combinations

DEADLINE = time.monotonic() + 870


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def n_of(r):
    if r % 2 == 0:
        return 2 ** ((r + 2) // 2) - 2
    return 5 * 2 ** ((r - 3) // 2) - 2


def verify(witness):
    """Rebuild from the edge list, independently of the search's bit masks."""
    check_time()
    vertices = witness["vertices"]
    k = len(vertices)
    neighbors = {v: set() for v in vertices}
    if len(neighbors) != k:
        return False

    for u, v in witness["edges"]:
        check_time()
        if u not in neighbors or v not in neighbors or u == v or v in neighbors[u]:
            return False
        neighbors[u].add(v)
        neighbors[v].add(u)

    for u, v in combinations(vertices, 2):
        check_time()
        if neighbors[u] == neighbors[v]:
            return False

    # Integer elimination: each pivot is nonzero, so scaling a row by it
    # and subtracting a multiple of the pivot row preserves real rank.
    a = [[int(v in neighbors[u]) for v in vertices] for u in vertices]
    rank = 0
    for col in range(k):
        check_time()
        pivot = next((i for i in range(rank, k) if a[i][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        for i in range(rank + 1, k):
            check_time()
            p, q = a[rank][col], a[i][col]
            if q:
                a[i] = [p * x - q * y for x, y in zip(a[i], a[rank])]
        rank += 1

    if rank < 2 or rank != witness["r"]:
        return False
    if rank % 2 == 0:
        return k + 2 > 2 ** (rank // 2 + 1)
    return k + 2 > 5 * 2 ** ((rank - 3) // 2)


def search(done):
    # Orders below 2 cannot have rank >= 2. A single graph larger than
    # n(r) suffices because m(r) is a maximum, not a prescribed order.
    for k in (2, 3):
        check_time()
        for mask in range(1 << (k * (k - 1) // 2)):
            check_time()
            rows = [0] * k
            edges = []
            for bit, (i, j) in enumerate(combinations(range(k), 2)):
                check_time()
                if mask & (1 << bit):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                    edges.append([i + 1, j + 1])

            # Strict reading: rows must be distinct; one zero row is allowed.
            if edges and len(set(rows)) == k:
                # Any edge has a principal minor of determinant -1. At
                # order 3 the full determinant is 2*A12*A13*A23.
                r = 3 if k == 3 and len(edges) == 3 else 2
                if k > n_of(r):
                    w = {"r": r, "vertices": list(range(1, k + 1)), "edges": edges}
                    if not verify(w):
                        return "error", None, "Independent verification rejected the candidate."
                    done[k] += 1
                    return (
                        "counterexample",
                        w,
                        f"The reduced graph has order {k} and rank {r}, but n({r}) = {n_of(r)}.",
                    )
            done[k] += 1
    return "none_found", None, "No graph in the checked range exceeded the proposed maximum."


def main():
    done = {2: 0, 3: 0}
    try:
        status, witness, note = search(done)
    except TimeoutError:
        status, witness, note = "none_found", None, "The deadline was reached without a verified counterexample."

    ranges = "; ".join(f"k={k}: 0..{count - 1}" for k, count in done.items() if count)
    checked = (
        "Completed labeled graphs on 1..k, inclusive mask ranges, with bits "
        "from least significant upward encoding pairs in lexicographic order: "
        + (ranges or "none")
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
