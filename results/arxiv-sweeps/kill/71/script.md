```python
import time

DEADLINE = time.monotonic() + 840  # Leave time for unwinding and JSON output.

import json
from itertools import product


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def watched(items):
    for item in items:
        tick()
        yield item


def require(condition, message):
    if not condition:
        raise ValueError(message)


# No previously checked order range was reported. Search a targeted family,
# not an exhaustive catalogue. The conjecture need not assume connectedness:
# a connected witness suffices. Deletions are of edges, never vertices.
#
# A centre has three leaf neighbours. From each leaf run two wires through
# a chain of blocks; the two far wires end at distinct common vertices p,q.
# A block is an 8-cycle with chords 1--5 and 3--7, left ports 0,4 and right
# ports 2,6. It is the Petersen graph minus two adjacent vertices.
#
# Exactly two centre spokes belong to any spanning 2-factor. On each of
# those arms exactly one wire at each cut belongs to the factor, by parity.
# This motivates long arms, but is NOT used to restrict the factors tested.
MAX_SUM = 12
BAD = 10**6  # A finite score is at most the graph order, at most 102 here.
LABELS = range(3)
PAIRS = range(9)  # Ordered wire labels (x,y) encoded as 3*x+y.


def price(a, b, c):
    # Label 0 is a matching edge; the other two labels mark factor edges.
    if (a == 0) + (b == 0) + (c == 0) != 1:
        return BAD
    return int(a == b or a == c or b == c)


# For a fixed 2-factor, alternating labels 1,2 around each cycle incurs
# minimum cost zero on an even cycle and one on an odd cycle. Conversely
# every finite-cost assignment defines a spanning 2-factor. Thus the global
# minimum vertex cost is exactly oddness, not weak oddness or a bound.
TRIPLES = tuple((s, price(*s)) for s in product(LABELS, repeat=3)
                if s.count(0) == 1)


def block_table():
    table = [[BAD] * 9 for _ in PAIRS]
    for left, right in watched(product(PAIRS, repeat=2)):
        for chord1, chord3, wrap in product(LABELS, repeat=3):
            third = (left // 3, chord1, right // 3, chord3,
                     left % 3, chord1, right % 3, chord3)
            d = [BAD] * 3
            d[wrap] = 0
            for z in third:
                d = [min(d[x] + price(x, y, z) for x in LABELS)
                     for y in LABELS]
            table[left][right] = min(table[left][right], d[wrap])

    # Zero cost means a proper ordinary 3-edge-colouring. The two left
    # wires must then agree. Joining them at a leaf makes an uncolourable
    # core even without the right wires: their missing colours could always
    # be supplied independently at the distinct degree-two right terminals.
    require(all(table[l][r] != 0 for l in PAIRS if l // 3 != l % 3
                for r in PAIRS), "left-port obstruction failed")
    require(all(table[4*x][4*x] == 0 for x in LABELS),
            "constant wire colouring is unavailable")
    return table


def arm_tables():
    block = block_table()
    chain = block
    arms = [None]
    # Only constant-size boundary tables, capped at MAX_SUM-2 arm lengths.
    for k in watched(range(1, MAX_SUM - 1)):
        if k > 1:
            chain = [[min(chain[l][m] + block[m][r] for m in PAIRS)
                      for r in PAIRS] for l in PAIRS]
        arms.append([[min(price(s, l // 3, l % 3) + chain[l][r]
                          for l in PAIRS) for r in PAIRS] for s in LABELS])
    return arms


def oddness(lengths, arms):
    best = BAD
    for (s, x), (p, y), (q, z) in watched(product(TRIPLES, repeat=3)):
        value = x + y + z
        for i in range(3):
            value += arms[lengths[i]][s[i]][3*p[i] + q[i]]
        best = min(best, value)
    require(best < BAD, "no spanning 2-factor in generated case")
    return best


def cases():
    for total in watched(range(3, MAX_SUM + 1)):
        for a in range(1, total // 3 + 1):
            for b in range(a, (total - a) // 2 + 1):
                yield a, b, total - a - b


def make_witness(lengths):
    edges, colours, cores = [], [], []
    n = 6  # Centre 0, far vertices 1,2, leaves 3,4,5.

    def add(u, v, colour):
        edges.append([u, v])
        colours.append(colour)

    for i, length in enumerate(lengths):
        leaf = 3 + i
        wire = 1 + i
        rim = (1 + (i + 1) % 3, 1 + (i + 2) % 3)
        add(0, leaf, rim[0])
        ends = (leaf, leaf)
        for j in watched(range(length)):
            b = n
            n += 8
            if j == 0:
                cores.append([leaf] + list(range(b, b + 8)))
            add(ends[0], b, wire)
            add(ends[1], b + 4, None if j == 0 else wire)
            for h in range(8):
                add(b + h, b + (h + 1) % 8, rim[h % 2])
            add(b + 1, b + 5, wire)
            add(b + 3, b + 7, wire)
            ends = (b + 2, b + 6)
        add(ends[0], 1, wire)
        add(ends[1], 2, wire)

    return {"n": n, "edges": edges, "edge_colors": colours,
            "uncolorable_vertex_sets": cores}


# Independent verifier below: no port tables, factor labels, or assumptions
# about the topology of the supplied edge list.
def three_colourable(n, edges):
    used = [0] * n

    def assign(i):
        tick()
        if i == len(edges):
            return True
        u, v = edges[i]
        for bit in (1, 2, 4):
            if (used[u] | used[v]) & bit:
                continue
            used[u] ^= bit
            used[v] ^= bit
            if assign(i + 1):
                return True
            used[u] ^= bit
            used[v] ^= bit
        return False

    return assign(0)


def matching_oddness(adj):
    n = len(adj)
    full = (1 << n) - 1
    neighbours = [sum(1 << w for w in row) for row in adj]
    mate = [-1] * n
    best = n + 1

    def count_odd_cycles():
        unseen = full
        count = 0
        while unseen:
            tick()
            start = (unseen & -unseen).bit_length() - 1
            prev, v, parity = -1, start, 0
            while True:
                tick()
                unseen &= ~(1 << v)
                parity ^= 1
                w = next(u for u in adj[v] if u != mate[v] and u != prev)
                prev, v = v, w
                if v == start:
                    break
            count += parity
        return count

    def visit(free):
        nonlocal best
        tick()
        if not free:
            best = min(best, count_odd_cycles())
            return
        scan = free
        smallest = 4
        while scan:
            tick()
            bit = scan & -scan
            scan ^= bit
            v = bit.bit_length() - 1
            opts = free & neighbours[v]
            if not opts:
                return
            degree = bin(opts).count("1")
            if degree < smallest:
                smallest, pivot, choices = degree, v, opts
                if degree == 1:
                    break
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            w = bit.bit_length() - 1
            mate[pivot], mate[w] = w, pivot
            visit(free ^ (1 << pivot) ^ bit)
            mate[pivot] = mate[w] = -1

    visit(full)
    require(best <= n, "verifier found no perfect matching")
    return best


def verify(witness, prediction):
    n, edges = witness["n"], witness["edges"]
    colours = witness["edge_colors"]
    require(type(n) is int and n > 0, "invalid witness order")
    require(len(colours) == len(edges), "colour certificate length mismatch")
    adj = [[] for _ in range(n)]
    used = [set() for _ in range(n)]
    deleted = 0
    for (u, v), c in watched(zip(edges, colours)):
        require(type(u) is int and type(v) is int and 0 <= u < n and
                0 <= v < n and u != v and v not in adj[u], "not a simple graph")
        adj[u].append(v)
        adj[v].append(u)
        if c is None:
            deleted += 1
        else:
            require(type(c) is int and c in (1, 2, 3) and
                    c not in used[u] and c not in used[v], "invalid edge colouring")
            used[u].add(c)
            used[v].add(c)
    require(all(len(row) == 3 for row in adj), "graph is not cubic")

    # This bridge test also works for disconnected graphs.
    for u, v in watched(edges):
        seen, stack = {u}, [u]
        while stack and v not in seen:
            tick()
            x = stack.pop()
            for y in adj[x]:
                if (x == u and y == v) or (x == v and y == u):
                    continue
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        require(v in seen, "graph has a bridge")

    # Every successful deletion set must hit an internal edge of each of
    # these disjoint subgraphs. Check their uncolourability from scratch.
    cores = witness["uncolorable_vertex_sets"]
    require(len(cores) == deleted == 3, "resistance certificate size mismatch")
    occupied = set()
    for vertices in watched(cores):
        group = set(vertices)
        require(occupied.isdisjoint(group) and all(0 <= v < n for v in group),
                "invalid obstruction vertex sets")
        occupied.update(group)
        internal = [(u, v) for u, v in watched(edges) if u in group and v in group]
        require(not three_colourable(n, internal), "claimed obstruction is colourable")

    actual = matching_oddness(adj)
    require(actual == prediction, "independent oddness computations disagree")
    require(actual > 2 * deleted, "strict conjecture violation not verified")
    witness.update(oddness=actual, resistance=deleted)


def main():
    count, last, witness = 0, None, None
    try:
        arms = arm_tables()
        for lengths in watched(cases()):
            # Three disjoint first-block obstructions give r >= 3; the
            # explicit colouring in make_witness gives r <= 3 for every case.
            omega = oddness(lengths, arms)
            if omega > 6:
                candidate = make_witness(lengths)
                verify(candidate, omega)
                witness = candidate
            count += 1
            last = lengths
            if witness is not None:
                break

        if witness is None:
            status, note = "none_found", "No violation was found in the stated family range."
        else:
            status = "counterexample"
            note = (f"Direct verification gives oddness {witness['oddness']} and "
                    f"resistance {witness['resistance']} on {witness['n']} vertices.")
    except TimeUp:
        status, witness = "none_found", None
        note = "The time budget expired before a counterexample was independently verified."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    checked = (f"{count} completed graphs of the three-arm family defined in this script, "
               "1 <= a <= b <= c, n = 6 + 8*(a+b+c), in increasing (a+b+c,a,b,c) order")
    checked += f" through {last} inclusive" if last is not None else "; no completed triple"
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
