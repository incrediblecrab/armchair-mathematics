```python
import time

START = time.monotonic()

import json
from functools import lru_cache
from itertools import combinations

# No enumeration range was reported. Search the suggested range, then continue
# through 16 edges if time permits. Fewer edges come first, then fewer vertices.
MAX_N = 7
MAX_M = 16
deadline = START + 840  # Reserve time for independent verification and output.
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class DeadlineReached(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise DeadlineReached


def connected(rows):
    seen = pending = 1
    while pending:
        tick()
        bit = pending & -pending
        new = rows[bit.bit_length() - 1] & ~seen
        pending = (pending ^ bit) | new
        seen |= new
    return seen == (1 << len(rows)) - 1


def canonical(rows):
    # Degrees are already nonincreasing. Within degree ties, retain the
    # lexicographically greatest sequence of lower-triangular row masks.
    n = len(rows)
    degrees = tuple(map(popcount, rows))
    target = tuple(rows[i] & ((1 << i) - 1) for i in range(n))

    def larger(prefix, used):
        tick()
        i = len(prefix)
        if i == n:
            return False
        for v in range(n):
            if used & (1 << v) or degrees[v] != degrees[i]:
                continue
            row = sum(1 << j for j, u in enumerate(prefix) if rows[v] & (1 << u))
            # Every degree-preserving partial permutation can be completed.
            if row > target[i]:
                return True
            if row == target[i] and larger(prefix + (v,), used | (1 << v)):
                return True
        return False

    return not larger((), 0)


def supports(n, m):
    rows = [0] * n

    def grow(i, previous_degree, size):
        tick()
        if i == n:
            if connected(rows) and canonical(rows):
                yield tuple(rows)
            return
        back = sum(1 << j for j in range(i) if rows[j] & (1 << i))
        back_degree = popcount(back)
        for mask in range(1 << (n - i - 1)):
            tick()
            added = popcount(mask)
            degree = back_degree + added
            if 0 < degree <= previous_degree and size + added <= m:
                rows[i] = back | (mask << (i + 1))
                yield from grow(i + 1, degree, size + added)

    yield from grow(0, n - 1, 0)


def slot(u, v):
    if u > v:
        u, v = v, u
    return v * (v - 1) // 2 + u


def distribute(weights, bounds, i, excess):
    tick()
    pos, minimum = bounds[i]
    if i + 1 == len(bounds):
        weights[pos] = minimum + excess
        yield bytes(weights)
        return
    for extra in range(excess + 1):
        tick()
        weights[pos] = minimum + extra
        yield from distribute(weights, bounds, i + 1, excess - extra)


def instances(n, m):
    # Strict reading: a connected graph is nonempty. The single vertex with
    # no edges is included; its one empty orientation satisfies both predicates.
    if n == 1:
        if m == 0:
            yield b""
        return
    if m < n:
        return  # A nontrivial connected bridgeless graph has minimum degree 2.

    for rows in supports(n, m):
        tick()
        bounds = []
        work = list(rows)
        for v in range(1, n):
            for u in range(v):
                if not rows[v] & (1 << u):
                    continue
                work[v] ^= 1 << u
                work[u] ^= 1 << v
                # A support bridge needs at least two copies; this condition
                # on all support bridges is also sufficient for bridgelessness.
                minimum = 1 if connected(work) else 2
                bounds.append((slot(u, v), minimum))
                work[u], work[v] = rows[u], rows[v]
        excess = m - sum(minimum for _, minimum in bounds)
        if excess >= 0:
            weights = bytearray(n * (n - 1) // 2)
            yield from distribute(weights, bounds, 0, excess)


@lru_cache(maxsize=65536)
def counts(n, weights):
    """Return (a, z, t), where z = sum over edge subsets F of (-1)^components(V,F)."""
    tick()
    if n == 1:
        return 1, -1, 1

    v = n - 1
    cut = v * (v - 1) // 2
    row = weights[cut:]
    u = next((i for i, k in enumerate(row) if k), None)
    if u is None:
        a, z, _ = counts(v, weights[:cut])
        return a, -z, 0  # Isolated vertex in a graph with at least two vertices.

    # Delete or contract the whole bundle uv, merging other parallel bundles.
    k = row[u]
    pos = cut + u
    deleted = weights[:pos] + b"\x00" + weights[pos + 1:]
    contracted = bytearray(weights[:cut])
    for j, multiplicity in enumerate(row):
        if j != u and multiplicity:
            contracted[slot(j, u)] += multiplicity
    ad, zd, td = counts(n, deleted)
    ac, zc, tc = counts(v, bytes(contracted))

    # a = (-1)^n times the chromatic polynomial at -1, so a adds across
    # deletion/contraction of a support edge. For z there are 2^k-1 nonempty
    # bundle subsets; for a tree there are k ways to take exactly one copy.
    # On a connected graph, the subset expansion of T(0,2) gives c = -z.
    return ad + ac, zd + ((1 << k) - 1) * zc, td + k * tc


def verify(n, edges, expected_m):
    """Use only the explicit edge list and the three defining predicates."""
    tick()
    m = len(edges)
    if n < 1 or m != expected_m:
        raise ValueError("invalid candidate size")
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("invalid endpoint or loop")

    def spans(edge_ids):
        neighbors = [[] for _ in range(n)]
        for eid in edge_ids:
            u, v = edges[eid]
            neighbors[u].append(v)
            neighbors[v].append(u)
        stack, seen = [0], {0}
        while stack:
            tick()
            for v in neighbors[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return len(seen) == n

    ids = range(m)
    if not spans(ids):
        raise ValueError("candidate is disconnected")
    for dropped in ids:
        tick()
        if not spans(i for i in ids if i != dropped):
            raise ValueError("candidate has a bridge")

    t = 0
    for subset in combinations(ids, n - 1):
        tick()
        # A connected subset of exactly n-1 distinct edges is a spanning tree.
        t += spans(subset)

    a = c = 0
    for mask in range(1 << m):
        tick()
        arcs = []
        reach = [0] * n
        for i, (u, v) in enumerate(edges):
            if mask & (1 << i):
                u, v = v, u
            arcs.append((u, v))
            reach[u] |= 1 << v
        for k in range(n):
            tick()
            for u in range(n):
                if reach[u] & (1 << k):
                    reach[u] |= reach[k]
        # An arc u->v belongs to a cycle exactly when v can reach u.
        cyclic_edges = sum((reach[v] >> u) & 1 for u, v in arcs)
        a += cyclic_edges == 0
        c += cyclic_edges == m
    return a, c, t


def main():
    global deadline
    m, n = 0, 1
    in_cell = total = 0
    verifying = False

    def result(status, note, witness=None, finished=False):
        scope = (
            f"Connected loopless bridgeless undirected multigraphs with "
            f"1 <= n <= {MAX_N} and 0 <= m <= {MAX_M}"
        )
        if finished:
            scope += ": all"
        else:
            scope += (
                f": all cells lexicographically before (m,n)=({m},{n}), "
                f"plus the first {in_cell} admissible assignments at ({m},{n}) "
                f"in this script's generation order"
            )
        scope += f"; {total} assignments tested (weighted isomorphs can repeat)."
        return {"status": status, "checked": scope, "witness": witness, "note": note}

    try:
        for m in range(MAX_M + 1):
            for n in range(1, MAX_N + 1):
                in_cell = 0
                tick()
                for weights in instances(n, m):
                    tick()
                    a, z, t = counts(n, weights)
                    c = -z
                    total += 1
                    in_cell += 1
                    if a * c >= t * t:
                        continue

                    verifying = True
                    deadline = START + 888
                    edges = []
                    pos = 0
                    for v in range(1, n):
                        for u in range(v):
                            edges.extend([(u, v)] * weights[pos])
                            pos += 1
                    av, cv, tv = verify(n, edges, m)
                    if (av, cv, tv) != (a, c, t) or av * cv >= tv * tv:
                        raise ValueError("independent verification did not confirm the result")
                    witness = {"n": n, "edges": edges, "a": av, "c": cv, "t": tv}
                    return result(
                        "counterexample",
                        "Direct enumeration confirmed the domain hypotheses and strict violation.",
                        witness,
                    )
        return result("none_found", "The finite search range was exhausted.", finished=True)
    except DeadlineReached:
        if verifying:
            return result("error", "Independent verification did not finish before its deadline.")
        return result("none_found", "The search reached its wall-time cutoff.")
    except (ArithmeticError, LookupError, MemoryError, RuntimeError, TypeError, ValueError) as exc:
        return result("error", f"Computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
