```python
import time
from collections import Counter
from itertools import combinations
import json


def connected(adj):
    seen = {0}
    stack = [0]
    while stack:
        for v, _ in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == len(adj)


def find_certificate(adj):
    for center, neighbors in enumerate(adj):
        leaves = [(v, k) for v, k in neighbors if len(adj[v]) == 1]
        if len(leaves) >= 2:
            (u, a), (v, b) = leaves[:2]
            # z[u] = w[b], z[v] = -w[a]; the proposed eigenvector is sqrt(D) z.
            z = [None] * len(adj)
            z[u], z[v] = (1, b), (-1, a)
            return center, z
    return None


def verify_and_encode(n, edges, zero_at, z):
    # Independent check from the definition, without assuming any leaf structure:
    # for x = sqrt(D) z, (Lx - x)[i] = -sum_j W[i,j] z[j] / sqrt(d[i]).
    terms = [t for t in z if t is not None]
    if len(z) != n or not (0 <= zero_at < n) or z[zero_at] is not None or not terms:
        raise ValueError("invalid zero-coordinate certificate")
    if any(s not in (-1, 1) or not (0 <= k < len(edges)) for s, k in terms):
        raise ValueError("invalid signed weight monomial")

    degree = [[] for _ in range(n)]
    numerator = [Counter() for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        for i, j in ((u, v), (v, u)):
            degree[i].append(f"w{k}")
            if z[j] is not None:
                sign, h = z[j]
                # Sorted indices identify the commutative monomial w[k]*w[h].
                numerator[i][tuple(sorted((k, h)))] += sign

    if not all(degree) or any(any(row.values()) for row in numerator):
        raise ArithmeticError("normalized Laplacian residual did not vanish identically")

    # Each nonzero coordinate is a signed positive weight times a positive root.
    x = ["0"] * n
    for i, term in enumerate(z):
        if term is not None:
            sign, k = term
            x[i] = ("-" if sign < 0 else "") + f"w{k}*sqrt({'+'.join(degree[i])})"
    return {
        "vertices": list(range(n)),
        "edges": [[u, v, f"w{k}"] for k, (u, v) in enumerate(edges)],
        "weight_domain": "Each named weight independently ranges over all positive reals.",
        "eigenvalue": 1,
        "eigenvector": x,
        "zero_coordinate": zero_at,
    }


def search(checked, deadline):
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for m in range(n - 1, len(pairs) + 1):
            for edges in combinations(pairs, m):
                if time.monotonic() >= deadline:
                    return "none_found", None, "The search stopped at its wall-time cutoff."
                adj = [[] for _ in range(n)]
                for k, (u, v) in enumerate(edges):
                    adj[u].append((v, k))
                    adj[v].append((u, k))
                if not connected(adj):
                    continue
                cert = find_certificate(adj)
                checked.append((n, edges))
                if cert is not None:
                    witness = verify_and_encode(n, edges, *cert)
                    return "counterexample", witness, (
                        "For every positive weighting the displayed nonzero eigenvector "
                        "has a zero coordinate, refuting generic separation."
                    )
    return "none_found", None, "No common-neighbor leaf pair was found in the tested supports."


if __name__ == "__main__":
    checked = []
    try:
        status, witness, note = search(checked, time.monotonic() + 840)
    except Exception as exc:
        status, witness, note = "error", None, f"Search failed with {type(exc).__name__}: {exc}."
    print(json.dumps({
        "status": status,
        "checked": "Common-neighbor leaf-pair test on these connected supports "
                   "[vertex count, edge list], in order: " + json.dumps(checked),
        "witness": witness,
        "note": note,
    }))
```
