```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from functools import lru_cache
from itertools import chain, combinations, permutations, product

SEARCH_END = START + 850
VERIFY_END = START + 890
MAX_PAIRS = 10  # Includes the suggested nine-pair range and one more layer.


class Deadline(Exception):
    pass


def poll(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def support_key(n, edges):
    """Canonical adjacency mask: only equal-degree vertices need permuting."""
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    blocks = [[v for v in range(n) if deg[v] == d] for d in sorted(set(deg))]
    bit = [[1 << (min(i, j) * n + max(i, j)) for j in range(n)]
           for i in range(n)]
    best = None
    for order in product(*(permutations(block) for block in blocks)):
        poll()
        label = [0] * n
        for i, v in enumerate(chain.from_iterable(order)):
            label[v] = i
        code = sum(bit[label[u]][label[v]] for u, v in edges)
        if best is None or code < best:
            best = code
    return best


@lru_cache(None)
def supports(n, p):
    # For n >= 3 the support must be 2-connected: two components after
    # deleting v would each need >= 17 edges to v, but d(v) <= 18.
    # Enumerate 2-connected supports by open ears. Starting with a cycle,
    # any remaining component has two distinct attachments to the current
    # subgraph, giving an ear; remaining chords are ears with no new vertex.
    poll()
    if n == 2:
        return (((0, 1),),) if p == 1 else ()
    if p < n or p > n * (n - 1) // 2:
        return ()
    if p == n:
        cycle = [(i, i + 1) for i in range(n - 1)] + [(0, n - 1)]
        return (tuple(sorted(cycle)),)

    representatives = {}
    for k in range(3, n + 1):
        for base in supports(k, p - (n - k + 1)):
            for u, v in combinations(range(k), 2):
                if k == n and (u, v) in base:
                    continue
                path = (u, *range(k, n), v)
                ear = tuple((min(a, b), max(a, b))
                            for a, b in zip(path, path[1:]))
                edges = tuple(sorted(base + ear))
                representatives.setdefault(support_key(n, edges), edges)
    return tuple(sorted(representatives.values()))


def multiplicities(edges, degrees):
    n = len(degrees)
    # The cut {u,v} has size d(u)+d(v)-2*m(u,v) when n > 2.
    cap = [((degrees[u] + degrees[v] - 17) // 2 if n > 2 else min(degrees))
           for u, v in edges]
    left = list(degrees)
    weights = [0] * len(edges)

    def visit(remaining):
        poll()
        if not remaining:
            if not any(left):
                yield tuple(weights)
            return

        low = [0] * n
        high = [0] * n
        for i in remaining:
            u, v = edges[i]
            low[u] += 1
            low[v] += 1
            high[u] += cap[i]
            high[v] += cap[i]
        if any(not low[v] <= left[v] <= high[v] for v in range(n)):
            return

        best = None
        for i in remaining:
            u, v = edges[i]
            lo = max(1, left[u] - high[u] + cap[i], left[v] - high[v] + cap[i])
            hi = min(cap[i], left[u] - low[u] + 1, left[v] - low[v] + 1)
            if hi < lo:
                return
            choice = (hi - lo, i, lo, hi)
            if best is None or choice < best:
                best = choice

        _, i, lo, hi = best
        u, v = edges[i]
        rest = tuple(j for j in remaining if j != i)
        for w in range(lo, hi + 1):
            weights[i] = w
            left[u] -= w
            left[v] -= w
            yield from visit(rest)
            left[u] += w
            left[v] += w

    yield from visit(tuple(range(len(edges))))


def balance_options(degrees):
    rows = []
    sign = 1
    for d in degrees:
        row = [2 * o - d for o in range(d + 1) if (2 * o - d) % 9 == 0]
        # Try zero on even vertices and alternating signs on odd ones first.
        row.sort(key=lambda b: (abs(b), sign * b))
        rows.append(row)
        if d % 2:
            sign = -sign
    return rows


@lru_cache(maxsize=256)
def requirements(b):
    sums = [0]
    for x in b[:-1]:
        sums += [s + x for s in sums]
    return tuple((mask - 1, abs(s)) for mask, s in enumerate(sums)
                 if abs(s) > 17)


def orientable(rows, cuts):
    # Assigning each edge a tail with quotas o is a bipartite matching
    # problem. Hall's condition is o(S) >= |E(S)| for every vertex set S:
    # internal edges must use slots in S, and these inequalities suffice
    # for every collection of edges by taking S to be its endpoints.
    # With total quota |E|, using S and its complement gives exactly
    # |sum_{v in S}(2*o(v)-d(v))| <= cut(S).
    for b in product(*rows):
        poll()
        if sum(b) == 0 and all(cuts[i] >= need for i, need in requirements(b)):
            return True
    return False


def independently_refutes(witness):
    """Expand parallel copies, recount every cut, then match individual tails."""
    n = witness["n"]
    copies = []
    degree = [0] * n
    for u, v, m in witness["edges"]:
        if not (0 <= u < v < n and m > 0):
            return False
        for _ in range(m):
            copies.append((u, v))
            degree[u] += 1
            degree[v] += 1
    if any(d not in (17, 18) for d in degree):
        return False

    attained_17 = False
    for r in range(1, n):
        for side in combinations(range(n), r):
            poll(VERIFY_END)
            inside = set(side)
            size = sum((u in inside) != (v in inside) for u, v in copies)
            if size < 17:
                return False
            attained_17 |= size == 17
    if not attained_17:
        return False

    quotas = [[out for out in range(d + 1) if (out - (d - out)) % 9 == 0]
              for d in degree]
    for target in product(*quotas):
        poll(VERIFY_END)
        if sum(target) != len(copies):
            continue
        slots = []
        offset = 0
        for count in target:
            slots.append(tuple(range(offset, offset + count)))
            offset += count
        allowed = [slots[u] + slots[v] for u, v in copies]
        owner = [-1] * offset

        def augment(edge, seen):
            for slot in allowed[edge]:
                if seen[slot]:
                    continue
                seen[slot] = 1
                if owner[slot] == -1 or augment(owner[slot], seen):
                    owner[slot] = edge
                    return True
            return False

        if all(augment(i, bytearray(offset)) for i in range(len(copies))):
            return False
    return True


def search():
    done = []
    active = None
    finished = partial = 0
    verifying = False

    def result(status, note, witness=None):
        checked = (
            "Loopless multigraphs with degrees in {17,18} and minimum cut "
            "exactly 17; completed (vertex count, distinct adjacent pairs) "
            f"blocks: {done}; {finished} retained assignments tested there "
            "(all supports up to relabeling, weighted isomorphs may repeat)"
        )
        if active is not None:
            checked += (f"; additionally the first {partial} retained assignments "
                        f"in script order in block {active}")
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # A 2-connected support has n <= p. Start with the smallest cycle
        # ranks: fixing degrees leaves at most p-n+1 free multiplicities.
        jobs = [(2, 1)] + sorted(
            ((n, p) for p in range(3, MAX_PAIRS + 1) for n in range(3, p + 1)
             if p <= n * (n - 1) // 2),
            key=lambda job: (job[1] - job[0] + 1, job[1]),
        )
        for n, p in jobs:
            active = (n, p)
            partial = 0
            for edges in supports(n, p):
                # Exactly one side of each proper cut omits the last vertex.
                crossing = [
                    tuple(i for i, (u, v) in enumerate(edges)
                          if ((mask >> u) ^ (mask >> v)) & 1)
                    for mask in range(1, 1 << (n - 1))
                ]
                for degrees in product((17, 18), repeat=n):
                    poll()
                    # Odd total degree is impossible; all-even degrees
                    # make every cut even, so the minimum cannot be 17.
                    if sum(degrees) % 2 or 17 not in degrees:
                        continue
                    rows = balance_options(degrees)
                    for w in multiplicities(edges, degrees):
                        cuts = [sum(map(w.__getitem__, indices))
                                for indices in crossing]
                        if min(cuts) != 17:
                            continue
                        if not orientable(rows, cuts):
                            candidate = {"n": n, "edges": [
                                [u, v, m] for (u, v), m in zip(edges, w)
                            ]}
                            verifying = True
                            if not independently_refutes(candidate):
                                raise RuntimeError("independent verification disagreed")
                            partial += 1
                            return result(
                                "counterexample",
                                "Independent cut counts and individual-edge tail "
                                "matching confirmed the counterexample.",
                                candidate,
                            )
                        partial += 1
            finished += partial
            done.append(active)
            active = None

        return result("none_found", "Every retained graph admitted a modulo-9 orientation.")
    except Deadline:
        if verifying:
            return result("error", "Independent verification did not finish before its deadline.")
        return result("none_found", "The wall-time guard stopped the search at the reported prefix.")
    except Exception as exc:
        return result("error", f"The computation failed ({type(exc).__name__}: {exc}).")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
