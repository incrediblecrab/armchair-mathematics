```python
import time

START = time.monotonic()
DEADLINE = START + 810

import itertools
import json
from collections import Counter
from math import gcd


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def timed(iterable):
    for item in iterable:
        tick()
        yield item


# Cells are {root}, A, B, C. Each triple is (cell, cell, weight factor).
# These are proposed equitable cells, NOT initial colors or isomorphism labels.
LINKS = {
    "path":     ((0, 1, 1), (1, 2, 1), (2, 3, 3)),
    "fork":     ((0, 2, 1), (1, 2, 1), (2, 3, 3)),
    "arch":     ((0, 1, 1), (0, 3, 2), (1, 2, 1), (2, 3, 3)),
    "triangle": ((0, 1, 1), (1, 2, 1), (2, 3, 3), (1, 3, 5)),
}


def transport(left, right, factor):
    # Intersect two partitions of [0,s*t) into equal integer intervals.
    # After division by g, row totals are t/g and column totals are s/g.
    # Reordering one partition changes the support but preserves both totals.
    s, t = len(left), len(right)
    g = gcd(s, t)
    i = j = x = 0
    while x < s * t:
        tick()
        a, b = (i + 1) * t, (j + 1) * s
        y = min(a, b)
        yield left[i], right[j], factor * ((y - x) // g)
        i += (a == y)
        j += (b == y)
        x = y


def batches():
    # Visit large parameters before factorial enumeration can consume the budget.
    for q in timed((1, 2, 4, 8, 16, 32, 64)):
        yield "probe", "path", (q, 2*q + 1, 4*q + 2)
        yield "probe", "fork", (2*q, 3*q, 2*q)
        yield "probe", "arch", (q, 2*q, q)
        yield "probe", "triangle", (q, q + 1, q + 2)

    for q in timed(range(2, 33)):
        for topology, size in timed((
            ("path", (2*q, 3*q, 4*q)),
            ("fork", (q + 1, 2*q, 3*q - 1)),
            ("arch", (q, 2*q + 1, q + 1)),
            ("triangle", (q, q, 2*q)),
        )):
            yield "structured", topology, size

    for b in timed(range(2, 8)):
        for a, c, topology in timed(itertools.product(
                range(1, 8), range(1, 8), LINKS)):
            yield "permutations", topology, (a, b, c)


def orders(b, stage):
    p = tuple(range(b))
    if stage == "permutations":
        yield from timed(itertools.permutations(p))
        return
    candidates = [p, p[1:] + p[:1]]
    if stage == "structured":
        h = b // 2
        candidates.extend((
            p[::2] + p[1::2],
            p[:h][::-1] + p[h:],
            p[:h] + p[h:][::-1],
            p[h:] + p[:h],
            tuple(sorted(p, key=lambda x: (x % 3, x))),
        ))
        for i in timed(sorted({0, max(0, h - 1), max(0, b - 2)})):
            if i + 1 < b:
                candidates.append(p[:i] + (i + 1, i) + p[i+2:])
    yield from timed(dict.fromkeys(candidates))


def variants(size, stage):
    a, b, c = size
    d = gcd(a, gcd(b, c))
    for copies in timed(range(1, d + 1)):
        if d % copies or (stage == "probe" and copies not in (1, d)):
            continue
        base = tuple(x // copies for x in size)
        allowed = sum(1 << i for i, x in enumerate(base) if x % 2 == 0)
        masks = sorted({0, allowed}) if stage == "probe" else range(8)
        for p in timed(orders(base[1], stage)):
            for mask in timed(masks):
                if mask & ~allowed:
                    continue
                styles = (0,) if not mask or stage == "probe" else range(4)
                for style in timed(styles):
                    yield copies, p, mask, style


def construct(nx, topology, size, copies, p, mask, style):
    a, b, c = size
    base = tuple(x // copies for x in size)
    offsets = (1, 1 + a, 1 + a + b)
    graph = nx.Graph()
    graph.add_nodes_from(range(1 + a + b + c))
    for k in timed(range(copies)):
        cells = [(0,)]
        for start, n in zip(offsets, base):
            x = start + k*n
            cells.append(tuple(range(x, x + n)))
        permuted = tuple(cells[2][i] for i in timed(p))
        for i, j, factor in LINKS[topology]:
            left = permuted if (i, j) == (2, 3) else cells[i]
            for u, v, w in transport(left, cells[j], factor):
                graph.add_edge(u, v, m=w)
        for i in (1, 2, 3):
            if not (mask & (1 << (i - 1))):
                continue
            row = permuted if i == 2 and style in (1, 3) else cells[i]
            if style == 1:
                row = row[1:] + row[:1]
            if style == 2:
                pairs = zip(row[:len(row)//2], reversed(row))
            else:
                pairs = zip(row[::2], row[1::2])
            for u, v in timed(pairs):
                graph.add_edge(u, v, m=7 + i)
    return graph


def check_quotient(graph, topology, size, mask):
    # This formula holds for every parameter, including root coalescences:
    # copying petals multiplies only the root's outgoing totals.
    sizes = (1,) + size
    table = [[0]*4 for _ in range(4)]
    for i, j, f in LINKS[topology]:
        g = gcd(sizes[i], sizes[j])
        table[i][j] = f * (sizes[j] // g)
        table[j][i] = f * (sizes[i] // g)
    for i in (1, 2, 3):
        if mask & (1 << (i - 1)):
            table[i][i] = 7 + i
    cells = [i for i, n in enumerate(sizes) for _ in timed(range(n))]
    for v in timed(graph):
        counts = [0]*4
        for u, data in timed(graph[v].items()):
            counts[cells[u]] += data["m"]
        if counts != table[cells[v]]:
            raise ValueError("the realized graph disagrees with the quotient formula")


def outer_order(nx, graph):
    # A graph is outerplanar iff its cone is planar. The rotation at the
    # apex gives a circular order in which the support edges do not cross.
    cone = graph.copy()
    cone.add_edges_from((-1, v) for v in timed(graph))
    planar, embedding = nx.check_planarity(cone)
    tick()
    return tuple(embedding.neighbors_cw_order(-1)) if planar else None


def rooted_code(nx, graph, order):
    # In a 2-connected outerplanar block the outer Hamilton cycle is
    # unique: a chord separates the two open arcs and cannot lie on a
    # Hamilton cycle. At an entry vertex only reversal remains to try.
    rank = {v: i for i, v in enumerate(order)}
    blocks = []
    incident = [[] for _ in graph]
    for vertices in timed(nx.biconnected_components(graph)):
        idx = len(blocks)
        cycle = sorted(vertices, key=rank.__getitem__)
        edges = []
        for u in timed(cycle):
            incident[u].append(idx)
            for v, data in timed(graph[u].items()):
                if u < v and v in vertices:
                    edges.append((u, v, data["m"]))
        blocks.append((cycle, edges))

    def vertex(v, parent):
        return tuple(sorted(block(v, j) for j in timed(incident[v])
                            if j != parent))

    def block(entry, j):
        cycle, edges = blocks[j]
        k = cycle.index(entry)
        forward = cycle[k:] + cycle[:k]
        children = {v: vertex(v, j) for v in timed(forward[1:])}

        def layout(seq):
            pos = {v: i for i, v in enumerate(seq)}
            rows = []
            for u, v, w in timed(edges):
                x, y = sorted((pos[u], pos[v]))
                rows.append((x, y, w))
            return (len(seq), tuple(sorted(rows)),
                    tuple(children[v] for v in timed(seq[1:])))

        return min(layout(forward), layout(forward[:1] + forward[:0:-1]))

    return vertex(0, -1)


def serialize(graph, order):
    return {
        "n": len(graph), "root": 0, "outer_order": order,
        "edges": sorted((min(u, v), max(u, v), w)
                        for u, v, w in timed(graph.edges.data("m"))),
    }


def read_certificate(nx, obj):
    n, root, order = obj["n"], obj["root"], obj["outer_order"]
    if n < 1 or not 0 <= root < n or sorted(order) != list(range(n)):
        raise ValueError("invalid vertices, root, or outer order")
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    pos = {v: i for i, v in enumerate(order)}
    chords = []
    for u, v, w in timed(obj["edges"]):
        if not (0 <= u < v < n and type(w) is int and w > 0):
            raise ValueError("invalid support edge or multiplicity")
        if graph.has_edge(u, v):
            raise ValueError("duplicate support edge")
        graph.add_edge(u, v, m=w)
        a, b = sorted((pos[u], pos[v]))
        for c, d in timed(chords):
            if a < c < b < d or c < a < d < b:
                raise ValueError("crossing in the outer-face certificate")
        chords.append((a, b))
    if not nx.is_connected(graph):
        raise ValueError("disconnected support")
    return graph


def same_refinement(graphs, roots, weighted):
    # Direct synchronous refinement on the disjoint union; no proposed
    # cells, embedding, or separately assigned color names enter this test.
    colors = [[int(v == r) for v in range(len(g))]
              for g, r in zip(graphs, roots)]
    old_count = len(set(itertools.chain.from_iterable(colors)))
    while True:
        tick()
        names = {}
        new = []
        for graph, old in zip(graphs, colors):
            row = []
            for v in timed(range(len(graph))):
                totals = Counter()
                for u, data in timed(graph[v].items()):
                    totals[old[u]] += data["m"] if weighted else 1
                sig = old[v], tuple(sorted(totals.items()))
                row.append(names.setdefault(sig, len(names)))
            new.append(row)
        if Counter(new[0]) != Counter(new[1]):
            return False
        if len(names) == old_count:
            return True
        colors, old_count = new, len(names)


def verify(nx, pair):
    graphs = [read_certificate(nx, obj) for obj in pair]
    roots = [obj["root"] for obj in pair]
    if not same_refinement(graphs, roots, True):
        raise ValueError("direct weighted color refinement distinguishes the pair")
    # Unequal support colors already disprove isomorphism. Otherwise use
    # an independent exact isomorphism algorithm on the explicit objects.
    if not same_refinement(graphs, roots, False):
        return

    class Matcher(nx.algorithms.isomorphism.GraphMatcher):
        def semantic_feasibility(self, u, v):
            tick()
            return ((u == roots[0]) == (v == roots[1])
                    and super().semantic_feasibility(u, v))

    matcher = Matcher(*graphs, edge_match=lambda x, y: x["m"] == y["m"])
    if matcher.is_isomorphic():
        raise ValueError("a root- and multiplicity-preserving isomorphism exists")


def main():
    global DEADLINE
    done = admitted = comparisons = 0
    last = None
    pending = False
    witness = None
    status = "none_found"
    note = "No counterexample was found in the completed construction batches."
    try:
        import networkx as nx

        for stage, topology, size in timed(batches()):
            # Same sizes, topology and mask imply the same quotient, hence
            # identical shared-name color histograms at EVERY round by induction.
            first = {}
            for index, args in enumerate(timed(variants(size, stage)), 1):
                copies, p, mask, style = args
                graph = construct(nx, topology, size, copies, p, mask, style)
                order = outer_order(nx, graph)
                if order is not None:
                    if not nx.is_connected(graph):
                        raise ValueError("a constructed support is disconnected")
                    check_quotient(graph, topology, size, mask)
                    code = rooted_code(nx, graph, order)
                    if mask in first:
                        old_code, old_obj = first[mask]
                        if code != old_code:
                            pending = True
                            DEADLINE = START + 875
                            pair = [old_obj, serialize(graph, order)]
                            verify(nx, pair)
                            witness = {"graphs": pair}
                            status = "counterexample"
                            note = "Direct shared-name refinement collides on the certified nonisomorphic rooted outerplanar multigraphs."
                        comparisons += 1
                    else:
                        first[mask] = (code, serialize(graph, order))
                    admitted += 1
                done += 1
                last = (stage, topology, size, index)
                if witness is not None:
                    break
            if witness is not None:
                break
    except OutOfTime:
        if pending:
            status = "error"
            note = "A candidate remained unverified at the verification deadline."
        else:
            note = "The search deadline stopped enumeration after the reported completed prefix."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"Search failed with {type(exc).__name__}: {exc}."

    checked = (
        f"First {done} generated cases in batches()/variants() order, counting "
        f"repeated constructions; last completed (stage, topology, total cell "
        f"sizes, 1-based variant index) = {last!r}; {admitted} connected "
        f"outerplanar cases admitted, {comparisons} exact rooted-code comparisons "
        f"against the first admitted case of the same matching mask in its batch."
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness,
                          note=note), separators=(",", ":")))


if __name__ == "__main__":
    main()
```
