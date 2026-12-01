```python
from time import monotonic

DEADLINE = monotonic() + 880  # Leave time for unwinding and printing.
from itertools import combinations, permutations, product
import json


class Deadline(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise Deadline


# Strict reading: both shores of a cut must be nonempty. Orders 0 and 1
# are trivially orientable. Loops cancel, so no witness needs loops.
# Exact cut 13, degrees 13/14, and the support bounds restrict the search,
# not the conjecture. Vertices are labeled 0 through n-1.
def canonical_degrees(n, support, bit):
    deg = [0] * n
    for u, v in support:
        deg[u] += 1
        deg[v] += 1

    # For n >= 3, the cut of {u,v} gives 2*m_uv <= d_u+d_v-13 <= 15.
    # Thus a single neighbor cannot supply degree 13.
    if n >= 3 and min(deg) < 2:
        return None
    if deg != sorted(deg, reverse=True):
        return None

    reached = 1
    while True:
        tick()
        old = reached
        for u, v in support:
            ends = (1 << u) | (1 << v)
            if reached & ends:
                reached |= ends
        if reached == old:
            break
    if reached != (1 << n) - 1:
        return None

    # Among labelings with sorted support degrees, keep the least support
    # bitmask. Only the support is canonicalized; all its weights are tried.
    key = sum(bit[u][v] for u, v in support)
    for p in permutations(range(n)):
        tick()
        if any(deg[i] != deg[p[i]] for i in range(n)):
            continue
        if sum(bit[p[u]][p[v]] for u, v in support) < key:
            return None
    return deg


def candidates(n, q):
    pairs = tuple(combinations(range(n), 2))
    bit = [[1 << (min(u, v) * n + max(u, v)) for v in range(n)]
           for u in range(n)]
    cap = 14 if n == 2 else 7

    for support in combinations(pairs, q):
        tick()
        left = canonical_degrees(n, support, bit)
        if left is None:
            continue
        d = [0] * n
        weights = [0] * q

        def assign(i):
            tick()
            if i == q:
                # If all degrees are even, every cut is even.
                if 13 in d:
                    yield support, tuple(weights), tuple(d)
                return
            u, v = support[i]
            left[u] -= 1
            left[v] -= 1
            lo = max(1, 13 - d[u] - cap * left[u],
                     13 - d[v] - cap * left[v])
            hi = min(cap, 14 - d[u] - left[u], 14 - d[v] - left[v])
            for w in range(lo, hi + 1):
                tick()
                weights[i] = w
                d[u] += w
                d[v] += w
                yield from assign(i + 1)
                d[u] -= w
                d[v] -= w
            left[u] += 1
            left[v] += 1

        yield from assign(0)


def shores(n, smallest):
    for k in range(smallest, n // 2 + 1):
        for s in combinations(range(n), k):
            tick()
            if 2 * k != n or s[0] == 0:
                yield s


def classify(support, weights, d):
    """None: outside the cut range; True: orientable; False: candidate."""
    n = len(d)
    adj = [[0] * n for _ in range(n)]
    for (u, v), w in zip(support, weights):
        if n > 2 and d[u] + d[v] - 2 * w < 13:
            return None
        adj[u][v] = adj[v][u] = w

    def cut(s):
        return (sum(d[v] for v in s)
                - 2 * sum(adj[u][v] for u, v in combinations(s, 2)))

    # Singleton cuts were enforced by construction, including one of size
    # 13. Nonadjacent pairs have cut at least 26.
    for s in shores(n, 3):
        if cut(s) < 13:
            return None

    # b = outdegree - indegree. These are ALL legal values, with a
    # balanced tuple first. In particular, degree 14 permits +/-14.
    choices = []
    sign = 7
    for degree in d:
        if degree == 13:
            choices.append((sign, -sign))
            sign = -sign
        else:
            choices.append((0, 14, -14))

    # For o=(d+b)/2 and sum(b)=0, matching edges to endpoint tail slots
    # is possible iff o(S) >= |E(S)| for every S (Hall's criterion).
    # Using both shores, this is exactly |b(S)| <= cut(S). The two sides
    # have equal parity, so a cut >=13 cannot violate a demand <=14.
    for b in product(*choices):
        tick()
        if sum(b) != 0:
            continue
        if sum(x for x in b if x > 0) <= 14:
            return True
        for s in shores(n, 2):  # Singletons already satisfy |b_v| <= d_v.
            demand = abs(sum(b[v] for v in s))
            if demand > 14 and demand > cut(s):
                break
        else:
            return True
    return False


def independently_refutes(graph):
    """Rebuild individual edges; use neither the cut formula nor Hall inequalities."""
    n = graph["vertices"]
    edges = []
    degree = [0] * n
    for u, v, m in graph["edges"]:
        tick()
        if not (0 <= u < v < n and 1 <= m <= 14):
            return False
        edges.extend([(u, v)] * m)
        degree[u] += m
        degree[v] += m
    if n < 2 or any(d not in (13, 14) for d in degree):
        return False

    least = len(edges)
    for mask in range(1, (1 << n) - 1):
        tick()
        crossing = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
        if crossing < 13:
            return False
        least = min(least, crossing)
    if least != 13:
        return False

    legal = [tuple(o for o in range(d + 1) if (2 * o - d) % 7 == 0)
             for d in degree]
    for out in product(*legal):
        tick()
        if sum(out) != len(edges):
            continue
        slots = []
        offset = 0
        for count in out:
            slots.append(range(offset, offset + count))
            offset += count
        owner = [-1] * offset

        def augment(e, seen):
            tick()
            for v in edges[e]:
                for j in slots[v]:
                    if not seen[j]:
                        seen[j] = 1
                        if owner[j] < 0 or augment(owner[j], seen):
                            owner[j] = e
                            return True
            return False

        for e in range(len(edges)):
            tick()
            if not augment(e, bytearray(offset)):
                break
        else:
            return False  # Every edge has a tail and every tail slot is full.
    return True


def main():
    # Prioritize the suggested range, then extend to eight vertices and
    # twelve pairs. Within each phase try fewer pairs, then fewer vertices.
    plan = sorted(((n, q) for n in range(2, 9)
                   for q in range(1 if n == 2 else n,
                                  min(12, n * (n - 1) // 2) + 1)),
                  key=lambda p: (not (p[0] <= 6 and p[1] <= 9), p[1], p[0]))
    done = []
    active = last = witness = None
    count = 0
    verifying = False
    status = "none_found"
    note = "The bounded search found no counterexample."
    try:
        for active in plan:
            last = None
            tick()
            n, q = active
            for support, weights, degrees in candidates(n, q):
                tick()
                result = classify(support, weights, degrees)
                if result is None:
                    continue
                if not result:
                    verifying = True
                    graph = {"vertices": n, "edges": [
                        [u, v, w] for (u, v), w in zip(support, weights)]}
                    if not independently_refutes(graph):
                        raise RuntimeError("independent verification rejected the candidate")
                    witness = graph
                    verifying = False
                    status = "counterexample"
                    note = "Independent cut counting and exhaustive tail matching verified the witness."
                count += 1
                last = (support, weights)
                if witness is not None:
                    break
            if witness is not None:
                break
            done.append(active)
            active = None
    except Deadline:
        if verifying:
            status = "error"
            note = "The deadline interrupted independent verification, so no witness is reported."
        else:
            note = "The time-limited search found no counterexample in the reported range."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"Search failed with {type(exc).__name__}: {exc}."

    checked = ("Loopless multigraphs up to relabeling with degrees in {13,14} "
               "and minimum cut exactly 13; complete (vertices, distinct pairs) "
               f"buckets: {json.dumps(done)}")
    if active is not None:
        checked += f"; partial bucket {json.dumps(active)}: "
        if last is None:
            checked += "no admissible weighting decided"
        else:
            checked += ("all admissible weightings through inclusive "
                        "(canonical support, aligned weights) in lexicographic order: "
                        + json.dumps(last))
    checked += f"; {count} admissible canonical-support weightings decided"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
