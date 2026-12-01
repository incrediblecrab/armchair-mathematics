```python
import time

START = time.monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 880

import json
from fractions import Fraction
from itertools import combinations

ORDERS = range(11, 17)


class Deadline(Exception):
    pass


def poll(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def lollipop(n, k):
    edges = set(combinations(range(k), 2))
    edges.add((0, k))
    edges.update((i, i + 1) for i in range(k, n - 1))
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1

    # Ground vertex 0. The inverse grounded Laplacian, padded with a
    # zero row and column at 0, is N/k. Its two blocks are independent:
    # (I+J)/k on the remaining clique and min(depth_i,depth_j) on the path.
    N = [[0] * n for _ in range(n)]
    for i in range(1, k):
        for j in range(1, k):
            N[i][j] = 1 + (i == j)
    for i in range(k, n):
        for j in range(k, n):
            N[i][j] = k * (min(i, j) - k + 1)
    return edges, (N, k, deg)


def toggle(state, move):
    N, D, deg = state
    u, v, sign = move
    # The grounded Laplacian changes by sign*b*b^T, b=e_u-e_v.
    # The determinant ratio is f/D; zero means disconnection.
    x = [row[u] - row[v] for row in N]
    f = D + sign * (x[u] - x[v])
    if f == 0:
        return None
    if f < 0:
        raise ArithmeticError("negative grounded determinant ratio")

    # Exact Sherman-Morrison update of the padded inverse N/D.
    B = [[f * a - sign * xi * xj for a, xj in zip(row, x)]
         for row, xi in zip(N, x)]
    d = deg.copy()
    d[u] += sign
    d[v] += sign
    return B, D * f, d


def score(state):
    N, D, deg = state
    vol = sum(deg)
    p = [sum(a * b for a, b in zip(row, deg)) for row in N]
    # For target v, the first-step system is Lh = deg - vol*e_v,
    # shifted to h[v]=0. Applying N/D gives both directions below.
    total = 0
    for u, row in enumerate(N):
        poll()
        for v in range(u + 1, len(N)):
            diff = p[u] - p[v]
            uv = diff + vol * (N[v][v] - row[v])
            vu = -diff + vol * (row[u] - row[v])
            total += max(uv, vu)
    return Fraction(total, D)


def neighbors(n, radius, edges, base):
    moves = [(u, v, -1 if (u, v) in edges else 1)
             for u, v in combinations(range(n), 2)]
    moves.sort(key=lambda m: -m[2])  # Stable: additions first, then deletions.
    for i in range(len(moves) - radius + 1):
        poll()
        a = moves[i]
        first = toggle(base, a)
        if radius == 1:
            yield (a,), first
        else:
            for j in range(i + 1, len(moves)):
                poll()
                b = moves[j]
                # If the first move disconnected the graph it was a deletion,
                # and every remaining move is also a deletion.
                yield (a, b), None if first is None else toggle(first, b)


def direct_score(n, edges):
    """Independent verifier: solve the defining equations for each target."""
    if type(n) is not int or n <= 10:
        raise ValueError("order outside the conjecture")
    adj = [set() for _ in range(n)]
    for u, v in edges:
        poll(VERIFY_END)
        if not (0 <= u < v < n) or v in adj[u]:
            raise ValueError("invalid or duplicate undirected edge")
        adj[u].add(v)
        adj[v].add(u)

    seen, stack = {0}, [0]
    while stack:
        poll(VERIFY_END)
        fresh = adj[stack.pop()] - seen
        seen.update(fresh)
        stack.extend(fresh)
    if len(seen) != n:
        raise ValueError("disconnected verification graph")

    H = [[Fraction(0)] * n for _ in range(n)]
    for t in range(n):
        poll(VERIFY_END)
        verts = [u for u in range(n) if u != t]
        m = len(verts)
        A = []
        for u in verts:
            poll(VERIFY_END)
            d = len(adj[u])
            A.append([Fraction(d if u == v else -int(v in adj[u]))
                      for v in verts] + [Fraction(d)])

        # A grounded Laplacian of a connected graph is positive definite,
        # so each pivot in this ordering must be positive.
        for c in range(m):
            poll(VERIFY_END)
            pivot = A[c][c]
            if pivot <= 0:
                raise ArithmeticError("nonpositive first-step pivot")
            for i in range(c + 1, m):
                poll(VERIFY_END)
                if A[i][c]:
                    factor = A[i][c] / pivot
                    for j in range(c, m + 1):
                        A[i][j] -= factor * A[c][j]

        for i in range(m - 1, -1, -1):
            poll(VERIFY_END)
            rest = sum(A[i][j] * H[verts[j]][t] for j in range(i + 1, m))
            H[verts[i]][t] = (A[i][m] - rest) / A[i][i]
        for u in verts:
            poll(VERIFY_END)
            if len(adj[u]) * (H[u][t] - 1) != sum(H[w][t] for w in adj[u]):
                raise ArithmeticError("nonzero first-step residual")

    return sum(max(H[u][v], H[v][u]) for u, v in combinations(range(n), 2))


def verify(n, edges, claimed, benchmark):
    edges = sorted(edges)
    actual = direct_score(n, edges)
    values = []
    for k in range(1, n):
        poll(VERIFY_END)
        # Rebuild independently, attaching the path at k-1 instead of 0.
        ref = list(combinations(range(k), 2))
        ref.extend((i, i + 1) for i in range(k - 1, n - 1))
        values.append(direct_score(n, ref))
    best = max(values)
    if actual != claimed or best != benchmark or actual <= best:
        raise ArithmeticError("independent verification did not confirm the candidate")
    return {"n": n, "edges": edges, "HT": str(actual), "M_n": str(best),
            "maximizing_k": [k for k, v in enumerate(values, 1) if v == best]}


def search(p):
    # Strict reading: all 1 <= k < n participate, including k=1 and
    # singleton paths; a tie never refutes the conjecture.
    benchmarks = {}
    for n in ORDERS:
        poll()
        best = 0
        for k in range(1, n):
            poll()
            _, base = lollipop(n, k)
            best = max(best, score(base))
            p["bases"] += 1
        benchmarks[n] = best

    # Cheaper one-toggle neighborhoods first, then two-toggle neighborhoods;
    # increase n within each tier. No catalogue of generated graphs is kept.
    for radius in (1, 2):
        poll()
        for n in ORDERS:
            poll()
            for k in range(1, n):
                poll()
                edges, base = lollipop(n, k)
                for changes, state in neighbors(n, radius, edges, base):
                    poll()
                    if state is None:
                        p["sets"] += 1
                        continue
                    value = score(state)
                    p["sets"] += 1
                    p["connected"] += 1
                    if value > benchmarks[n]:
                        p["verifying"] = True
                        graph = edges.symmetric_difference((u, v) for u, v, _ in changes)
                        return verify(n, graph, value, benchmarks[n])
    return None


def count_sets(n):
    q = n * (n - 1) // 2
    return (n - 1) * (q + q * (q - 1) // 2)


def main():
    p = {"bases": 0, "sets": 0, "connected": 0, "verifying": False}
    total = sum(count_sets(n) for n in ORDERS)
    witness = None
    try:
        witness = search(p)
        if witness is not None:
            status = "counterexample"
            note = "Independent first-step solves confirm a strict exceedance over every same-order lollipop."
        else:
            if p["sets"] != total:
                raise ArithmeticError("incomplete toggle enumeration")
            status = "none_found"
            note = "No connected graph in the tested neighborhoods strictly exceeded its lollipop benchmark."
    except Deadline:
        if p["verifying"]:
            status = "error"
            note = "The verification deadline expired before the candidate could be certified."
        else:
            status = "none_found"
            note = "The search deadline was reached without a strict exceedance in the completed prefix."
    except Exception as exc:
        status = "error"
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    checked = (
        f"Lollipop scores: first {p['bases']}/75 in increasing (n,k), "
        f"11<=n<=16 and 1<=k<n; tested the connected graphs among the first "
        f"{p['sets']}/{total} labelled toggle sets ({p['connected']} connected, "
        "counting repeats). Order is lexicographic in (toggle count 1 or 2, n, k, "
        "increasing tuple of move indices). Moves are absent pairs first, then "
        "present pairs, each lexicographic in (u,v) with u<v; clique 0..k-1, "
        "path k..n-1 in order, joining edge (0,k)."
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
