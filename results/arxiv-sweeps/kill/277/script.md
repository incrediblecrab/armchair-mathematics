```python
import time

START = time.monotonic()
SEARCH_END = START + 878
VERIFY_END = START + 890

import json
from fractions import Fraction
from itertools import combinations, groupby

MAX_N = 12
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class SearchExpired(Exception):
    pass


class Refutation(Exception):
    pass


def tick():
    if time.monotonic() >= SEARCH_END:
        raise SearchExpired


def verify_tick():
    if time.monotonic() >= VERIFY_END:
        raise RuntimeError("Independent verification exceeded its time budget")


def component(adj, mask):
    """Return one component of the induced graph, as a vertex mask."""
    seen = pending = mask & -mask
    while pending and seen != mask:
        # At most MAX_N vertex visits per call.
        bit = pending & -pending
        new = adj[bit.bit_length() - 1] & mask & ~seen
        pending = (pending ^ bit) | new
        seen |= new
    return seen


def degree_sequences(n, m):
    """Stream descending complement degree tuples, in lexicographic order."""
    ds = [m] * n

    def fill(i, total):
        tick()
        if i == n:
            if total % 2:
                return
            prefix = 0
            for j, d in enumerate(ds, 1):
                prefix += d
                if prefix > j * (j - 1) + sum(min(j, x) for x in ds[j:]):
                    return
            yield tuple(ds)
            return

        # Two complement isolates give a proved join: take them as one part.
        for d in range(0 if i == n - 1 else 1, ds[i - 1] + 1):
            ds[i] = d
            yield from fill(i + 1, total + d)

    yield from fill(1, m)


def canonical(adj, rows, initial_cells):
    """Is this the greatest row code over all degree-preserving labellings?"""
    def maximal(v, cells):
        if v <= 0:
            return True

        choices = cells[0]
        open_seen, closed_seen = set(), set()
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            nb = adj[bit.bit_length() - 1]

            # Exchanging twins in the same cell fixes the assigned prefix.
            if nb in open_seen or (nb | bit) in closed_seen:
                continue
            open_seen.add(nb)
            closed_seen.add(nb | bit)

            # Within each cell, putting neighbours first maximises this row
            # without changing earlier rows. Only tied prefixes need recursion.
            row = 0
            refined = []
            for cell in cells:
                available = cell & ~bit
                ones = available & nb
                zeros = available ^ ones
                if ones:
                    width = pop(ones)
                    row = (row << width) | ((1 << width) - 1)
                    refined.append(ones)
                if zeros:
                    row <<= pop(zeros)
                    refined.append(zeros)

            if row > rows[v]:
                return False
            if row == rows[v] and not maximal(v - 1, refined):
                return False
        return True

    return maximal(len(adj) - 1, initial_cells)


def graphs_of_degree(ds, consume):
    """Stream one representative per eligible complement isomorphism class."""
    n = len(ds)
    # Rows and columns run from the highest bit to the lowest. A row stores
    # just its entries strictly after the diagonal.
    rows = [0] * n
    cells = [(sum(1 for _ in group), d) for d, group in groupby(ds)]
    blocks = []
    pos = n
    for size, _ in cells:
        pos -= size
        blocks.append(((1 << size) - 1) << pos)

    # At most one isolate, necessarily bit 0 if present. A join with both
    # sides of size >= 2 exists iff the positive-degree support is disconnected:
    # each component in that support has at least two vertices.
    support = ((1 << n) - 1) ^ int(ds[-1] == 0)

    def build(v, cells):
        tick()
        if v < 0:
            adj = rows.copy()
            for i, bits in enumerate(rows):
                while bits:
                    bit = bits & -bits
                    bits ^= bit
                    adj[bit.bit_length() - 1] |= 1 << i
            if component(adj, support) == support and canonical(adj, rows, blocks):
                consume(adj)
            return

        size, demand = cells[0]
        rest = cells[1:]
        if size > 1:
            rest.insert(0, (size - 1, demand))
        child = []

        # A cell consists of vertices with identical degree and prefix column.
        # Every canonical matrix has its ones first within each such cell.
        # Trying their possible counts generates that matrix exactly once.
        def distribute(j, slots, left, row):
            tick()
            if j == len(rest):
                if left == 0:
                    rows[v] = row
                    build(v - 1, child)
                return

            length, residual = rest[j]
            lo = max(0, left - (slots - length))
            hi = min(length, left)
            if residual == v:
                lo = length  # All remaining edges at these vertices are forced.
            if residual == 0:
                hi = 0

            for x in range(lo, hi + 1):
                if x:
                    child.append((x, residual - 1))
                if x < length:
                    child.append((length - x, residual))
                ones = ((1 << x) - 1) << (slots - x)
                distribute(j + 1, slots - length, left - x, row | ones)
                if x < length:
                    child.pop()
                if x:
                    child.pop()

        distribute(0, v, demand, 0)

    build(n - 1, cells)


def verify(n, claimed_k, edges, claimed_counts, target):
    """Rebuild both graphs and count directly using vertex sets, not masks."""
    verify_tick()
    vertices = set(range(n))
    g = [set() for _ in vertices]
    for u, v in edges:
        if not (0 <= u < v < n) or v in g[u]:
            raise RuntimeError("Invalid edge in candidate witness")
        g[u].add(v)
        g[v].add(u)

    def connected(graph, chosen):
        root = next(iter(chosen))
        stack, seen = [root], {root}
        while stack:
            verify_tick()
            new = (graph[stack.pop()] & chosen) - seen
            seen.update(new)
            stack.extend(new)
        return seen == chosen

    k = min(map(len, g))
    if k != claimed_k or not (3 <= k < n) or not connected(g, vertices):
        raise RuntimeError("Candidate failed the conjecture's domain checks")
    if 3 * n <= 4 * (k + 1) or any(
        not connected(g, vertices - {v}) for v in vertices
    ):
        raise RuntimeError("Candidate failed the order or cut-vertex filter")
    for size in range(2, n // 2 + 1):
        for part in combinations(range(n), size):
            verify_tick()
            other = vertices.difference(part)
            if all(other <= g[v] for v in part):
                raise RuntimeError("Candidate failed the join filter")

    h = [set() for _ in vertices]
    for u, v in combinations(range(n), 2):
        if v < n - 1 or u < k:
            h[u].add(v)
            h[v].add(u)

    def direct(graph):
        total = count = 0
        for size in range(1, n + 1):
            for subset in combinations(range(n), size):
                verify_tick()
                if connected(graph, set(subset)):
                    count += 1
                    total += size
        return total, count

    counts = direct(g)
    ag = Fraction(*counts)
    ah = Fraction(*direct(h))
    if counts != claimed_counts or ah != Fraction(*target):
        raise RuntimeError("Independent counts disagree with the search")

    # Direct structural isomorphism test: deleting the exceptional vertex
    # must leave a clique, and it must have exactly k neighbours in that clique.
    iso = any(
        len(g[x]) == k
        and all(v in g[u] for u, v in combinations(vertices - {x}, 2))
        for x in vertices
    )
    if not (ag < ah or (ag == ah and not iso)):
        raise RuntimeError("Candidate did not independently refute the claim")

    return {"n": n, "k": k, "edges": edges, "A_G": str(ag), "A_H": str(ah)}


def main():
    through = 3
    finished_count = current_count = 0
    active = witness = None
    status = "none_found"
    note = "The configured order range was exhausted without a counterexample."

    def examine(complement):
        nonlocal current_count
        n = len(complement)
        full = (1 << n) - 1
        g = [full ^ (1 << v) ^ nb for v, nb in enumerate(complement)]

        # Strict reading: k is the actual minimum degree, not a lower bound;
        # equality is a failure only for a nonisomorphic graph.
        k = min(map(pop, g))
        if not (3 <= k < n and 3 * n > 4 * (k + 1)):
            raise RuntimeError("Generated graph violated the degree or order filter")
        if component(g, full) != full:
            return
        for v in range(n):
            remaining = full ^ (1 << v)
            if component(g, remaining) != remaining:
                return

        total = count = 0
        for mask in range(1, full + 1):
            tick()
            if component(g, mask) == mask:
                count += 1
                total += pop(mask)

        m = n - k - 1
        h_count = (1 << n) - (1 << m)
        num = n * h_count + 2 + (k - 1) * (1 << m)
        den = 2 * h_count
        diff = total * den - count * num

        # The complement has maximum degree m. It is a star plus isolates
        # exactly when those m edges at a maximum-degree vertex are all its edges.
        if diff < 0 or (diff == 0 and sum(map(pop, complement)) != 2 * m):
            edges = [(u, v) for u, v in combinations(range(n), 2) if g[u] & (1 << v)]
            result = verify(n, k, edges, (total, count), (num, den))
            current_count += 1
            raise Refutation(result)
        current_count += 1

    try:
        # No numerical computer-check endpoint was reported. Start with the
        # cheapest orders outside the proved cases and continue beyond n=9.
        for n in range(4, MAX_N + 1):
            active, current_count = n, 0
            tick()
            # 3n > 4(k+1) iff 4m > n, and k >= 3 iff m <= n-4.
            for m in range(n // 4 + 1, n - 3):
                tick()
                for ds in degree_sequences(n, m):
                    tick()
                    graphs_of_degree(ds, examine)
            through = n
            finished_count += current_count
            active = None
    except SearchExpired:
        note = "The search reached its time limit without a counterexample in the checked prefix."
    except Refutation as found:
        status, witness = "counterexample", found.args[0]
        note = "Independent induced-subset counts and an isomorphism check verified the refutation."
    except Exception as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        "Up to isomorphism, connected simple graphs with k=minimum degree >=3, "
        "n>=k+1, 3n>4(k+1), connected after every single-vertex deletion, "
        "and no join partition with both sides of size >=2; "
    )
    if through >= 4:
        checked += f"all orders 4 through {through} inclusive ({finished_count} graphs)"
    else:
        checked += "no completed orders"
    if active is not None:
        checked += (
            f"; first {current_count} eligible graphs at n={active} in this script's "
            "increasing m, lexicographic degree-tuple, depth-first row-fill order"
        )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
