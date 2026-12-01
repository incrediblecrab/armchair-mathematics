```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 890

import json
from collections import Counter
from fractions import Fraction


class Deadline(Exception):
    pass


def poll(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def graphs(n, m):
    """Stream one representative per connected isomorphism class at (n, m)."""
    bits = [1 << (n - 1 - i) for i in range(n)]
    rows = [0] * n  # rows[i] contains only neighbours numbered below i.
    adj = [0] * n

    # Use the lexicographically greatest sequence of lower-triangle row masks
    # among all vertex orders. Every prefix is canonical (otherwise reorder
    # it), and every prefix is connected: at the first zero row after row 0,
    # an unplaced neighbour of the prefix could give a strictly greater row.
    def canonical(size):
        if size <= 2:
            return True

        by_open, by_closed = {}, {}
        for i in range(size):
            a, b = adj[i], bits[i]
            by_open[a] = by_open.get(a, 0) | b
            by_closed[a | b] = by_closed.get(a | b, 0) | b
        twins = [by_open[adj[i]] | by_closed[adj[i] | bits[i]]
                 for i in range(size)]
        ordered_adj = [0] * size

        def larger(pos, remaining):
            poll()
            # Earlier rows tie. Find vertices whose row still ties, stopping
            # immediately if any vertex can improve its first differing bit.
            tied = remaining
            target = rows[pos]
            for j in range(pos):
                ones = tied & ordered_adj[j]
                if target & bits[j]:
                    if not ones:
                        return False
                    tied = ones
                elif ones:
                    return True
            if pos + 1 == size:
                return False
            while tied:
                b = tied & -tied
                i = n - b.bit_length()
                ordered_adj[pos] = adj[i]
                if larger(pos + 1, remaining ^ b):
                    return True
                # Swapping twins fixes every already selected vertex.
                tied &= ~twins[i]
            return False

        return not larger(0, ((1 << size) - 1) << (n - size))

    def extend(k, edges, limit):
        poll()
        if k == n:
            if edges == m:
                yield tuple(rows), tuple(adj)
            return

        left = n - k - 1
        # Later rows have between one edge each and k+1,...,n-1 edges.
        low = max(1, m - edges - left * (k + n) // 2)
        high = min(k, m - edges - left)
        shift = n - k
        cap = limit >> shift
        for degree in range(low, high + 1):
            x = (1 << degree) - 1
            while x <= cap:
                poll()
                mask = x << shift
                rows[k] = adj[k] = mask
                neighbours = [i for i in range(k) if mask & bits[i]]
                for i in neighbours:
                    adj[i] |= bits[k]
                if canonical(k + 1):
                    # A future vertex's profile on vertices 0,...,k-1
                    # cannot exceed row k: placing it at k would improve it.
                    bound = mask | (2 * bits[k] - 1)
                    yield from extend(k + 1, edges + degree, min(limit, bound))
                for i in neighbours:
                    adj[i] ^= bits[k]
                rows[k] = adj[k] = 0

                # Next larger integer of the same popcount, without a table.
                b = x & -x
                y = x + b
                x = y | (((x ^ y) // b) >> 2)

    yield from extend(1, 0, (1 << n) - 1)


def resistance_numerators(rows):
    """Exact grounded Laplacian inversion, with one common positive denominator."""
    n = len(rows)
    h = [[0] * n for _ in range(n)]
    extra = []
    # One earlier neighbour per nonroot vertex gives a spanning tree. Its
    # grounded inverse counts shared root-path edges; pad the root with zeros.
    for i in range(1, n):
        poll()
        x = rows[i]
        b = x & -x
        p = n - b.bit_length()
        for j in range(i):
            h[i][j] = h[j][i] = h[p][j]
        h[i][i] = h[p][p] + 1
        x ^= b
        while x:
            b = x & -x
            extra.append((i, n - b.bit_length()))
            x ^= b

    det = 1
    for u, v in extra:
        poll()
        # Adding a unit edge adds b*b^T to the grounded Laplacian.
        # h is its padded adjugate before the update. The determinant lemma
        # and rank-one inverse formula give the new adjugate, so division
        # by the old determinant is exact.
        col = [row[u] - row[v] for row in h]
        new_det = det + col[u] - col[v]
        if new_det <= 0:
            raise ArithmeticError("nonpositive grounded determinant")
        for i in range(1, n):
            z = col[i]
            h[i] = [(new_det * a - z * b) // det
                    for a, b in zip(h[i], col)]
        det = new_det

    diag = [h[i][i] for i in range(n)]
    return [[diag[i] + diag[j] - 2 * h[i][j] for j in range(n)]
            for i in range(n)]


def candidate(rows, adj):
    n = len(rows)
    r = resistance_numerators(rows)
    colours = [0] * n
    count = 1
    # Strict reading: include self, retain the old colour, and test only the
    # stable partition. Failure to distinguish automorphism orbits is not
    # itself a counterexample. A common denominator preserves all comparisons.
    while True:
        poll()
        ids, new = {}, []
        for i in range(n):
            key = (colours[i], tuple(sorted(zip(r[i], colours))))
            new.append(ids.setdefault(key, len(ids)))
        colours = new
        if len(ids) == count:
            break
        count = len(ids)

    degrees = [bin(a).count("1") for a in adj]
    for v in range(n):
        for u in range(v):
            if colours[u] == colours[v] and degrees[u] != degrees[v]:
                return {
                    "n": n,
                    "edges": [[i, j] for j in range(n) for i in range(j)
                              if rows[j] & (1 << (n - 1 - i))],
                    "stable_partition": [
                        [i for i in range(n) if colours[i] == c]
                        for c in range(count)
                    ],
                    "pair": [u, v],
                }
    return None


def unit_current_drop(lap, source, sink):
    """Direct Kirchhoff solve: ground sink, inject one ampere at source."""
    vertices = [i for i in range(len(lap)) if i != sink]
    a = [[Fraction(lap[i][j]) for j in vertices] + [Fraction(int(i == source))]
         for i in vertices]
    h = len(vertices)
    for k in range(h):
        poll(VERIFY_END)
        pivot = a[k][k]
        if pivot <= 0:  # Grounded connected Laplacians are positive definite.
            raise ArithmeticError("invalid Kirchhoff pivot")
        for i in range(k + 1, h):
            if a[i][k]:
                scale = a[i][k] / pivot
                for j in range(k + 1, h + 1):
                    a[i][j] -= scale * a[k][j]
                a[i][k] = 0
    voltage = [Fraction(0)] * h
    for i in range(h - 1, -1, -1):
        poll(VERIFY_END)
        voltage[i] = (a[i][-1] - sum(a[i][j] * voltage[j]
                                     for j in range(i + 1, h))) / a[i][i]
    return voltage[vertices.index(source)]


def verify(w, target_n, target_m):
    # Rebuild solely from the proposed witness; do not reuse search matrices,
    # colours, degree counts, or the canonical labelling.
    poll(VERIFY_END)
    n = w["n"]
    if n < 3 or n != target_n or len(w["edges"]) != target_m:
        raise ValueError("witness outside the requested layer")
    neighbours = [set() for _ in range(n)]
    for i, j in w["edges"]:
        poll(VERIFY_END)
        if not (0 <= i < j < n) or j in neighbours[i]:
            raise ValueError("invalid simple edge list")
        neighbours[i].add(j)
        neighbours[j].add(i)

    reached, stack = {0}, [0]
    while stack:
        poll(VERIFY_END)
        for j in neighbours[stack.pop()]:
            if j not in reached:
                reached.add(j)
                stack.append(j)
    if len(reached) != n:
        raise ValueError("disconnected witness")

    lap = [[len(neighbours[i]) if j == i else -int(j in neighbours[i])
            for j in range(n)] for i in range(n)]
    r = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for s in range(n):
        for t in range(s):
            poll(VERIFY_END)
            drop = unit_current_drop(lap, s, t)
            if drop <= 0:
                raise ArithmeticError("nonpositive voltage drop")
            r[s][t] = r[t][s] = drop

    # Independently split each old block by equality of resistance histograms
    # to every old block. Counter keys here are actual fractions.
    blocks = [list(range(n))]
    while True:
        poll(VERIFY_END)
        new = []
        for block in blocks:
            groups = []
            for v in block:
                poll(VERIFY_END)
                profile = [Counter(r[v][j] for j in other) for other in blocks]
                for representative, group in groups:
                    if profile == representative:
                        group.append(v)
                        break
                else:
                    groups.append((profile, [v]))
            new.extend(group for _, group in groups)
        if len(new) == len(blocks):
            break
        blocks = new

    if sorted(map(sorted, blocks)) != sorted(map(sorted, w["stable_partition"])):
        raise ValueError("independent stable partitions disagree")
    u, v = w["pair"]
    if not (0 <= u < n and 0 <= v < n and u != v):
        raise ValueError("invalid vertex pair")
    if len(neighbours[u]) == len(neighbours[v]) or not any(
            u in block and v in block for block in blocks):
        raise ValueError("pair does not refute the conjecture")


def run():
    layers = []
    stage = "search"

    def result(status, witness, note):
        ranges = []
        for n, m, count, complete in layers:
            extent = "all" if complete else "first"
            ranges.append(f"(n={n},m={m}): {extent} {count}")
        checked = (
            "Simple connected undirected graphs up to isomorphism; 'first' means "
            "the DFS prefix of lex-max lower-triangle encodings, appending rows "
            "by ascending (popcount, mask) with vertex 0 the high bit: "
            + ("; ".join(ranges) if ranges else "no graphs")
            + "; no other classes counted"
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # Sparsest layers first; at equal edge count try the lower cycle rank
        # first (fewer inverse updates). No restriction on cut vertices.
        for m in range(10, 20):
            for n in range(14, 10, -1):
                poll()
                if not n - 1 <= m <= n + 5:
                    continue
                layer = [n, m, 0, False]
                layers.append(layer)
                for rows, adj in graphs(n, m):
                    poll()
                    w = candidate(rows, adj)
                    if w is not None:
                        stage = "verification"
                        verify(w, n, m)
                        layer[2] += 1
                        return result("counterexample", w,
                                      "The verified pair has unequal degrees in one stable colour class.")
                    layer[2] += 1
                layer[3] = True
        return result("none_found", None, "No counterexample occurs in the listed layers.")
    except Deadline:
        if stage == "verification":
            return result("error", None, "Independent verification did not finish within its time budget.")
        return result("none_found", None, "The search reached its time limit without finding a counterexample in the checked range.")
    except Exception as exc:
        return result("error", None, f"The {stage} stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
