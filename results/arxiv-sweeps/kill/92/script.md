```python
import json
import time
from itertools import combinations, permutations

DEADLINE = time.monotonic() + 870


class TimeLimit(Exception):
    pass


class VerificationFailed(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def bfs_compare(adj, target, smaller):
    """Does a BFS labeling of connected adj have row masks < target (or == target)?"""
    def visit(i, order, labels):
        poll()
        if i == len(adj):
            return not smaller

        neighbors = adj[order[i]]
        fresh = tuple(v for v in neighbors if v not in labels)
        k = len(order)
        row = sum(1 << labels[v] for v in neighbors if v in labels)
        row |= ((1 << len(fresh)) - 1) << k
        if row != target[i]:
            return smaller and row < target[i]

        if not fresh:
            return visit(i + 1, order, labels)
        for p in permutations(fresh):  # At most three newly discovered neighbors.
            poll()
            extended = labels.copy()
            extended.update((v, k + j) for j, v in enumerate(p))
            if visit(i + 1, order + p, extended):
                return True
        return False

    for root in range(len(adj)):
        poll()
        if visit(0, (root,), {root: 0}):
            return True
    return False


def connected_cubic(n):
    adj = [[] for _ in range(n)]

    def fill(i, discovered):
        poll()
        if i == discovered:
            if discovered == n:
                rows = tuple(sum(1 << v for v in ns) for ns in adj)
                # The least BFS code is unique per isomorphism class. Each
                # labeled code has just one construction path in fill().
                if not bfs_compare(adj, rows, smaller=True):
                    yield rows
            return

        need = 3 - len(adj[i])
        available = [v for v in range(i + 1, discovered) if len(adj[v]) < 3]
        for old_count in range(min(need, len(available)), -1, -1):
            poll()
            end = discovered + need - old_count
            if end > n:
                continue
            # BFS numbers new vertices consecutively as they are discovered.
            for old in combinations(available, old_count):
                poll()
                chosen = old + tuple(range(discovered, end))
                for v in chosen:
                    adj[i].append(v)
                    adj[v].append(i)
                yield from fill(i + 1, end)
                for v in reversed(chosen):
                    adj[v].pop()
                    adj[i].pop()

    yield from fill(0, 1)


def cubic_graphs(n, previous=()):
    """Stream component multisets in nondecreasing (order, canonical code)."""
    poll()
    if n == 0:
        yield ()
        return
    for k in range(max(4, len(previous)), n + 1, 2):
        poll()
        if 0 < n - k < k:
            continue
        for head in connected_cubic(k):
            poll()
            if k == len(previous) and head < previous:
                continue
            for tail in cubic_graphs(n - k, head):
                poll()
                yield head + tuple(row << k for row in tail)


def bridgeless(rows):
    neighbors = [tuple(v for v in range(len(rows)) if row & (1 << v))
                 for row in rows]
    for u, ns in enumerate(neighbors):
        for v in ns:
            poll()
            if v < u:
                continue
            # Look for an alternative u-v path, without assuming connectivity.
            seen = {u}
            stack = [w for w in ns if w != v]
            while stack:
                poll()
                w = stack.pop()
                if w == v:
                    break
                if w not in seen:
                    seen.add(w)
                    stack.extend(neighbors[w])
            else:
                return False
    return True


def has_bisection(rows):
    n = len(rows)
    if n % 2:
        return False
    for subset in combinations(range(n), n // 2):
        poll()
        black = sum(1 << v for v in subset)
        for v, row in enumerate(rows):
            same = row & (black if black & (1 << v) else ~black)
            if same & (same - 1):
                break
        else:
            return True
    return False


def independently_verify(witness):
    """Check the emitted edge list, without using the generator or its predicates."""
    n, edges = witness["n"], witness["edges"]
    if type(n) is not int or n < 0:
        return False
    degree = [0] * n
    edge_set = set()
    for u, v in edges:
        poll()
        if not 0 <= u < v < n or (u, v) in edge_set:
            return False
        edge_set.add((u, v))
        degree[u] += 1
        degree[v] += 1
    if any(d != 3 for d in degree):
        return False

    def component_count(omitted):
        labels = list(range(n))
        for j, (u, v) in enumerate(edges):
            poll()
            if j != omitted and labels[u] != labels[v]:
                a, b = labels[u], labels[v]
                labels = [a if x == b else x for x in labels]
        return len(set(labels))

    baseline = component_count(None)
    for j in range(len(edges)):
        poll()
        if component_count(j) > baseline:
            return False

    if n == 10:
        pairs = tuple(frozenset(s) for s in combinations(range(1, 6), 2))
        for labeling in permutations(pairs):
            poll()
            if all(((u, v) in edge_set) == labeling[u].isdisjoint(labeling[v])
                   for u in range(n) for v in range(u + 1, n)):
                return False

    for word in range(1 << n):
        poll()
        color = [(word >> v) & 1 for v in range(n)]
        if 2 * sum(color) != n:
            continue
        same_degree = [0] * n
        for u, v in edges:
            poll()
            if color[u] == color[v]:
                same_degree[u] += 1
                same_degree[v] += 1
        if all(d <= 1 for d in same_degree):
            return False
    return True


def search(counts, complete):
    pairs = tuple(combinations(range(1, 6), 2))
    petersen = tuple(tuple(j for j, b in enumerate(pairs)
                           if a[0] not in b and a[1] not in b)
                     for a in pairs)

    # The empty graph has an empty bisection; nonempty simple cubic graphs
    # have even order at least four. Try smaller orders and components first.
    for n in range(4, 17, 2):
        poll()
        counts[n] = [0, 0]
        for rows in cubic_graphs(n):
            poll()
            # Strict reading: connectivity is not required. Only the whole
            # Petersen graph is excluded, not graphs with a Petersen component.
            eligible = bridgeless(rows) and not (
                n == 10 and bfs_compare(petersen, rows, smaller=False)
            )
            witness = None
            if eligible and not has_bisection(rows):
                witness = {"n": n, "edges": [
                    (u, v) for u, row in enumerate(rows)
                    for v in range(u + 1, n) if row & (1 << v)
                ]}
                if not independently_verify(witness):
                    raise VerificationFailed
            counts[n][0] += 1
            counts[n][1] += int(eligible)
            if witness is not None:
                return witness
        complete.add(n)
    return None


def main():
    counts, complete = {}, set()
    witness = None
    try:
        witness = search(counts, complete)
        if witness is None:
            status = "none_found"
            note = "Every eligible graph in the completed range admits a valid bisection."
        else:
            status = "counterexample"
            note = "Independent edge-list verification rejected every balanced coloring of this eligible graph."
    except TimeLimit:
        status = "none_found"
        note = "The wall-time guard stopped the search without a verified counterexample."
    except VerificationFailed:
        status = "error"
        note = "Independent verification rejected the proposed counterexample."

    coverage = "; ".join(
        f"n={n}: {'all' if n in complete else 'first'} {total} ({eligible} eligible)"
        for n, (total, eligible) in sorted(counts.items())
    )
    checked = ("Simple cubic isomorphism classes in generator order, counting only "
               "completed cases; eligible means bridgeless and not isomorphic to "
               "Petersen: " + (coverage or "no cases"))
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
