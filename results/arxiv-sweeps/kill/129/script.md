```python
import time

START = time.monotonic()
DEADLINE = START + 855  # Reserve time for independent verification and output.

import json
from collections import deque
from functools import lru_cache
from itertools import combinations, groupby

pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))
MAX_FACETS = 252  # max binomial(n, d) for n <= 10


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def degree_sequences(k, total, ceiling, prefix=()):
    """Stream nonincreasing degree sequences with minimum degree at least two."""
    tick()
    if k == 0:
        if total == 0:
            yield prefix
        return
    lo = max(2, (total + k - 1) // k)
    hi = min(ceiling, total - 2 * (k - 1))
    for v in range(lo, hi + 1):
        tick()
        yield from degree_sequences(k - 1, total - v, v, prefix + (v,))


def canonical(g, lower, initial_cells):
    """Is this the greatest row code among degree-ordered labellings?"""
    n = len(g)
    twins = [1 << i for i in range(n)]
    for i in range(n):
        tick()
        for j in range(i):
            if not ((g[i] ^ g[j]) & ~((1 << i) | (1 << j))):
                twins[i] |= 1 << j
                twins[j] |= 1 << i

    def better(i, cells):
        tick()
        if i <= 0:
            return False
        choices = cells[0]
        while choices:
            tick()
            b = choices & -choices
            v = b.bit_length() - 1
            choices &= ~twins[v]  # Swapping twins fixes the rest of the graph.
            row = 0
            refined = []
            for cell in cells:
                remaining = cell & ~b
                yes = remaining & g[v]
                no = remaining ^ yes
                # With the prefix fixed, neighbours first maximises this row.
                row = (row << pop(remaining)) | (((1 << pop(yes)) - 1) << pop(no))
                if yes:
                    refined.append(yes)
                if no:
                    refined.append(no)
            if row > lower[i] or (row == lower[i] and better(i - 1, refined)):
                return True
        return False

    return not better(n - 1, initial_cells)


def representatives(degrees):
    """Stream one graph per isomorphism class; vertex order is n-1 down to 0."""
    n = len(degrees)
    groups = tuple((len(tuple(run)), deg) for deg, run in groupby(degrees))
    initial = []
    left = n
    for size, _ in groups:
        left -= size
        initial.append(((1 << size) - 1) << left)
    lower = [0] * n

    def fill(i, cells):
        tick()
        if i < 0:
            g = lower.copy()
            for v, row in enumerate(lower):
                tick()
                while row:
                    b = row & -row
                    g[b.bit_length() - 1] |= 1 << v
                    row ^= b
            if canonical(g, lower, initial):
                yield tuple(g)
            return

        size, need = cells[0]
        if need > i:
            return
        tail = (((size - 1, need),) if size > 1 else ()) + cells[1:]

        # A cell has identical original degrees and identical prefix columns.
        # In a greatest code, the new neighbours in each cell form an initial
        # run. Its length determines both the row and the residual degrees.
        def split(j, left, need, row, parts):
            tick()
            if j == len(tail):
                if need == 0:
                    lower[i] = row
                    yield from fill(i - 1, parts)
                return
            size, residual = tail[j]
            if residual > i:
                return
            left -= size
            lo = max(0, need - left, size if residual == i else 0)
            hi = min(need, size) if residual else 0
            for take in range(lo, hi + 1):
                tick()
                rest = size - take
                new_parts = parts
                if take:
                    new_parts += ((take, residual - 1),)
                if rest:
                    new_parts += ((rest, residual),)
                run = ((1 << take) - 1) << rest
                yield from split(j + 1, left, need - take, (row << size) | run,
                                 new_parts)

        yield from split(0, i, need, 0, ())

    yield from fill(n - 1, groups)


def rank_limit(g):
    """Purity and nonflagness hold together iff min_maximal >= d < largest."""
    n = len(g)

    def maximal_sizes(p, x, size):
        tick()
        if not (p | x):
            yield size
            return
        pivot = ((p | x) & -(p | x)).bit_length() - 1
        choices = p & ~g[pivot]
        while choices:
            tick()
            b = choices & -choices
            adj = g[b.bit_length() - 1]
            yield from maximal_sizes(p & adj, x & adj, size + 1)
            p ^= b
            x |= b
            choices ^= b

    smallest, largest = n, 0
    for k in maximal_sizes((1 << n) - 1, 0, 0):
        tick()
        if k < 3:
            return 2
        smallest, largest = min(smallest, k), max(largest, k)
    return max(2, min(smallest, largest - 1))


def cliques(g, face, need, pool):
    """Stream extensions by exactly 'need' mutually adjacent vertices."""
    tick()
    if need == 0:
        yield face
        return
    while pop(pool) >= need:
        tick()
        b = pool & -pool
        pool ^= b
        yield from cliques(g, face | b, need - 1, pool & g[b.bit_length() - 1])


def search_rank(g, d):
    n = len(g)
    vertices = (1 << n) - 1

    @lru_cache(maxsize=128)
    def common(face):
        pool = vertices
        while face:
            tick()
            b = face & -face
            pool &= g[b.bit_length() - 1]
            face ^= b
        return pool

    def flood(start, fixed):
        # In an undirected graph, neighbours of layer k are in layers
        # k-1, k, k+1. No facet catalogue or all-pairs table is needed.
        previous, current = set(), {start}
        reached, distance = 0, 0
        while current:
            tick()
            reached += len(current)
            if reached > MAX_FACETS:
                raise RuntimeError("facet traversal exceeded its combinatorial bound")
            following = set()
            for f in current:
                tick()
                removable = f & ~fixed
                while removable:
                    tick()
                    b = removable & -removable
                    removable ^= b
                    ridge = f ^ b
                    insertable = common(ridge) & ~f
                    while insertable:
                        tick()
                        a = insertable & -insertable
                        insertable ^= a
                        h = ridge | a
                        if h not in previous and h not in current:
                            following.add(h)
            if not following:
                return reached, next(iter(current)), distance
            previous, current = current, following
            distance += 1

    # Strict reading: paths for a face must stay inside its containing
    # facets. For a ridge these facets are pairwise adjacent; for a facet
    # there is just one. The empty face is checked by the unrestricted BFS.
    for size in range(1, d - 1):
        tick()
        for face in cliques(g, 0, size, vertices):
            tick()
            incident = cliques(g, face, d - size, common(face))
            start = next(incident, None)
            if start is None:
                raise RuntimeError("purity screening missed an unextendible face")
            count = 1 + sum(1 for _ in incident)
            if count > 1 and flood(start, face)[0] != count:
                return None

    count = sum(1 for _ in cliques(g, 0, d, vertices))
    if not 1 <= count <= MAX_FACETS:
        raise RuntimeError("invalid facet count after purity screening")
    for start in cliques(g, 0, d, vertices):
        tick()
        reached, end, distance = flood(start, 0)
        if reached != count:
            return None
        if distance > n - d:
            return start, end, distance
    return None


def verify(w):
    """Rebuild from the output fields, without the search's clique or BFS code."""
    n, d = w["n"], w["d"]
    if not (5 <= n <= 10 and 3 <= d < n):
        return False
    vertices = range(n)
    edges = set()
    for u, v in w["edges"]:
        tick()
        if not (0 <= u < v < n) or (u, v) in edges:
            return False
        edges.update(((u, v), (v, u)))

    def clique(f):
        tick()
        return all(pair in edges for pair in combinations(f, 2))

    a, b = frozenset(w["facet_a"]), frozenset(w["facet_b"])
    for key, f in (("facet_a", a), ("facet_b", b)):
        if not (len(w[key]) == len(f) == d and f.issubset(vertices) and clique(f)):
            return False
    if a == b or not any(clique(t) for t in combinations(vertices, d + 1)):
        return False

    def incident(face):
        outside = tuple(v for v in vertices if v not in face)
        for extra in combinations(outside, d - len(face)):
            tick()
            f = face.union(extra)
            if clique(f):
                yield f

    actual = None
    for size in range(d + 1):
        tick()
        for t in combinations(vertices, size):
            tick()
            if not clique(t):
                continue
            face = frozenset(t)
            start = None if face else a
            count, seen = 0, 0
            for j, f in enumerate(incident(face)):
                tick()
                if start is None:
                    start = f
                if f == start:
                    seen = 1 << j
                count += 1
            # Every clique of size <= d, including each singleton, must
            # extend to a facet. This checks purity on the stated n vertices.
            if not count or not seen:
                return False
            full = (1 << count) - 1
            queue = deque([(start, 0)])
            while queue and seen != full:
                tick()
                u, distance = queue.popleft()
                for j, v in enumerate(incident(face)):
                    tick()
                    bit = 1 << j
                    if not (seen & bit) and len(u & v) == d - 1:
                        seen |= bit
                        queue.append((v, distance + 1))
                        if not face and v == b:
                            actual = distance + 1
            if seen != full:
                return False
    return actual == w["distance"] and actual is not None and actual > n - d


def main():
    global DEADLINE
    finished, m, count = 4, 5, 0
    active, upper, last = None, None, 2
    verifying = False

    def result(status, note, witness=None):
        completed = f"5..{finished}" if finished >= 5 else "none"
        checked = (
            "Nonflag scope: 5<=n<=10, 3<=d<n; minimum degree below 2 "
            "precludes purity. Fully covered n: " + completed
        )
        if finished < 10:
            checked += (
                f"; n={finished + 1}: all edge counts below {m}, then the first "
                f"{count} minimum-degree-at-least-2 representatives at {m} edges "
                "in the script's degree-sequence and row-split order"
            )
            if active is not None:
                ranks = f"3..{last}" if last >= 3 else "none"
                cutoff = str(upper) if upper is not None else "not yet determined"
                checked += (f"; partial graph (adjacency masks by vertex)={list(active)}, "
                            f"eligible rank cutoff={cutoff}, eligible ranks finished={ranks}")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # Flag cases are omitted because of the stated flag theorem, not
        # because flag complexes are outside the conjecture's domain.
        for n in range(5, 11):
            for m in range(n, n * (n - 1) // 2 + 1):
                count = 0
                tick()
                for degrees in degree_sequences(n, 2 * m, n - 1):
                    tick()
                    for g in representatives(degrees):
                        active, upper, last = g, None, 2
                        tick()
                        upper = rank_limit(g)
                        for d in range(3, upper + 1):
                            tick()
                            pair = search_rank(g, d)
                            if pair is not None:
                                verifying = True
                                DEADLINE = START + 885
                                a, b, distance = pair
                                witness = {
                                    "n": n, "d": d,
                                    "edges": [[u, v] for u in range(n)
                                              for v in range(u + 1, n) if g[u] & (1 << v)],
                                    "facet_a": [v for v in range(n) if a & (1 << v)],
                                    "facet_b": [v for v in range(n) if b & (1 << v)],
                                    "distance": distance,
                                }
                                if not verify(witness):
                                    return result("error", "Independent verification rejected the candidate.")
                                last = d
                                return result("counterexample",
                                              "Independent verification confirmed normality, purity and a facet distance exceeding n-d.",
                                              witness)
                            last = d
                        count += 1
                        active = None
            finished = n
        return result("none_found", "The specified nonflag search range was exhausted.")
    except OutOfTime:
        if verifying:
            return result("error", "Independent verification did not finish within the time budget.")
        return result("none_found", "The search reached its time cutoff without finding a counterexample.")
    except (RuntimeError, ArithmeticError, ValueError, TypeError, LookupError, MemoryError) as exc:
        return result("error", f"Computation failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main()))
```
