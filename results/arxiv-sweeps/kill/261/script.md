```python
from time import monotonic
from itertools import combinations
import json

DEADLINE = monotonic() + 880  # Leave time to unwind and print the result.
MAX_N = 14


class TimeUp(Exception):
    pass


class Found(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


# Strict reading: forbid all simple 3- and 5-cycles, not just induced ones.
# Component order counts vertices; L may be empty. Bipartite graphs are in
# the domain: one color class leaves only isolated vertices. Solutions unite
# across components, so only connected nonbipartite graphs need enumeration.

def small_components(adj, unseen):
    while unseen:
        tick()
        pending = unseen & -unseen
        unseen ^= pending
        size = 0
        while pending:
            tick()
            bit = pending & -pending
            pending ^= bit
            size += 1
            if size > 5:
                return False
            new = adj[bit.bit_length() - 1] & unseen
            unseen ^= new
            pending |= new
    return True


def has_solution(adj, kept, free):
    tick()
    if not free:
        return small_components(adj, kept)
    bit = free & -free
    rest = free ^ bit
    # Put this vertex in L (forcing its neighbors to stay), or keep it.
    return (has_solution(adj, kept ^ bit, rest & ~adj[bit.bit_length() - 1])
            or has_solution(adj, kept, rest))


def directly_refutes(n, edges):
    """Independent verifier on the actual output edges, without bitmask DFS."""
    if n < 1:
        return False
    nbr = [set() for _ in range(n)]
    for u, v in edges:
        tick()
        if not (0 <= u < n and 0 <= v < n) or u == v or v in nbr[u]:
            return False
        nbr[u].add(v)
        nbr[v].add(u)
        if len(nbr[u]) > 3 or len(nbr[v]) > 3:
            return False

    def take_component(unseen):
        stack = [unseen.pop()]
        size = 0
        while stack:
            tick()
            v = stack.pop()
            size += 1
            for w in nbr[v]:
                tick()
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
        return size

    vertices = set(range(n))
    if take_component(vertices.copy()) != n:
        return False

    def closes_short_odd_cycle(path):
        tick()
        if len(path) in (3, 5) and path[0] in nbr[path[-1]]:
            return True
        if len(path) < 5:
            for w in nbr[path[-1]]:
                tick()
                if w not in path and closes_short_odd_cycle(path + (w,)):
                    return True
        return False

    for v in range(n):
        tick()
        if closes_short_odd_cycle((v,)):
            return False

    for k in range(n + 1):
        tick()
        for subset in combinations(range(n), k):
            tick()
            deleted = set(subset)
            if any(not nbr[v].isdisjoint(deleted) for v in subset):
                continue
            unseen = vertices - deleted
            while unseen:
                tick()
                if take_component(unseen) > 5:
                    break
            else:
                return False  # This independent set works.
    return True


def least_dihedral_mask(m, g):
    full = (1 << g) - 1
    x = m
    y = int(f"{m:0{g}b}"[::-1], 2)
    for _ in range(g):
        tick()
        if x < m or y < m:
            return False
        x = ((x << 1) & full) | (x >> (g - 1))
        y = ((y << 1) & full) | (y >> (g - 1))
    return True


def neighbors(adj, bits):
    out = 0
    while bits:
        tick()
        bit = bits & -bits
        bits ^= bit
        out |= adj[bit.bit_length() - 1]
    return out


def forbidden_endpoints(adj, u, g):
    # Adding uv creates an odd cycle shorter than g iff there is already
    # an even walk from u to v of length <= g-3. One direction uses the
    # path around the cycle; the other uses the fact that an odd closed
    # walk contains an odd simple cycle no longer than the walk.
    reach = 1 << u
    for _ in range((g - 3) // 2):
        tick()
        reach |= neighbors(adj, neighbors(adj, reach))
    return reach


def enumerate_key(n, g, mask, consume):
    # A shortest odd cycle is chordless: a chord gives a shorter odd cycle.
    # Label it 0..g-1 in cyclic order, choosing a least dihedral attachment
    # mask. Subcubicity leaves at most one exterior neighbor per cycle site.
    adj = [0] * n

    def flip(i, j):
        adj[i] ^= 1 << j
        adj[j] ^= 1 << i

    for i in range(g):
        tick()
        flip(i, (i + 1) % g)

    # At row i, vertices [0,d) have been discovered. Any connected graph
    # rooted at this cycle can be labeled in discovery order: choose its
    # already discovered forward neighbors, then give its fresh neighbors
    # consecutive labels. This needs no isomorphism or permutation catalogue.
    def row(i, d):
        tick()
        if i == d:
            if d == n:
                consume(adj)
            return
        if i < g:
            slots = (mask >> i) & 1
            need_one = bool(slots)
        else:
            slots = 3 - adj[i].bit_count()
            need_one = False
        choose(i, d, max(i + 1, g), slots, need_one)

    def choose(i, d, first, slots, need_one):
        tick()
        if not slots:
            if not need_one:
                row(i + 1, d)
            return

        # No more old neighbors: try each possible number of fresh ones.
        limit = min(slots, n - d)
        for k in range(limit + 1):
            tick()
            if k:
                flip(i, d + k - 1)
            if k or not need_one:
                row(i + 1, d + k)
        for j in range(d, d + limit):
            tick()
            flip(i, j)

        # Otherwise choose the next old neighbor in increasing label order.
        # Recompute the forbidden mask after each edge in a multi-edge row.
        forbidden = None
        for j in range(first, d):
            tick()
            if adj[j].bit_count() >= 3:
                continue
            if forbidden is None:
                forbidden = forbidden_endpoints(adj, i, g)
            if forbidden & (1 << j):
                continue
            flip(i, j)
            choose(i, d, j + 1, slots - 1, False)
            flip(i, j)

    row(0, g)


class Search:
    def __init__(self):
        self.key = (7, 7, 0)
        self.here = 0
        self.total = 0
        self.finished = False

    def consume(self, adj):
        n = len(adj)
        full = (1 << n) - 1
        witness = None
        if not has_solution(adj, full, full):
            edges = []
            for v in range(n):
                tick()
                for u in range(v):
                    tick()
                    if adj[u] & (1 << v):
                        edges.append([u, v])
            if not directly_refutes(n, edges):
                raise RuntimeError("candidate failed independent verification")
            witness = {"n": n, "edges": edges}  # Vertex labels are 0..n-1.
        self.here += 1
        self.total += 1
        if witness is not None:
            raise Found(witness)

    def run(self):
        for n in range(7, MAX_N + 1):
            tick()
            # Small orders first; within an order, start with the fewest
            # vertices outside the marked shortest odd cycle.
            for g in range(n if n % 2 else n - 1, 6, -2):
                tick()
                for m in range(1 if n == g else 1 << g):
                    self.key = (n, g, m)
                    self.here = 0
                    tick()
                    if (m == 0) != (n == g) or m.bit_count() > 3 * (n - g):
                        continue
                    if least_dihedral_mask(m, g):
                        enumerate_key(n, g, m, self.consume)
        self.finished = True

    def coverage(self):
        prefix = "Bipartite components of every order by the color-class argument; "
        if self.finished:
            scope = f"all connected nonbipartite domain graphs on 7..{MAX_N} vertices"
        else:
            n, g, m = self.key
            scope = (
                f"connected nonbipartite domain graphs: all orders 7 <= order < {n}, "
                f"all odd girths > {g} at order {n}, all least dihedral attachment "
                f"masks < {m} at (order,girth)=({n},{g}), and the first {self.here} "
                f"completed graph encodings in script order at ({n},{g},{m})"
            )
        return prefix + scope + f"; {self.total} encodings tested, allowing isomorphic repeats"


def main():
    search = Search()
    status, witness = "none_found", None
    try:
        search.run()
        note = "The finite search finished without a counterexample."
    except TimeUp:
        note = "The wall-time guard stopped the search at the reported prefix."
    except Found as exc:
        status, witness = "counterexample", exc.args[0]
        note = "Independent verification confirmed that every independent set leaves a component of order at least six."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": search.coverage(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
