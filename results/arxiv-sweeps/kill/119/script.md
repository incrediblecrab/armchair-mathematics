```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from collections import namedtuple

# Leave time for independent verification, then for final JSON serialization.
SEARCH_END = START + 865
HARD_END = START + 890
deadline = SEARCH_END
MAX_ORDER = 20
CACHE_LIMIT = 64
Factor = namedtuple("Factor", "key adj q upper")
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


def bits(mask):
    while mask:
        tick()
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def mapping(n, row, target, active=None, interchangeable=False):
    """Find a homomorphism to target, or exhaust the exact search."""
    if active is None:
        active = (1 << n) - 1
    t = len(target)
    degree = [0] * n
    for v in bits(active):
        degree[v] = pop(row(v) & active)
    answer = [-1] * n

    def visit(left, domains, used):
        tick()
        if not left:
            return True
        best = (t + 1) * (n + 1)
        for u in bits(left):
            score = pop(domains[u]) * (n + 1) - degree[u]
            if score < best:
                v, best = u, score
        rest = left ^ (1 << v)
        neighbors = row(v) & rest
        choices = domains[v]
        if interchangeable:
            # Only for a complete target: unused color names are equivalent.
            choices &= (1 << min(t, used + 1)) - 1
        for x in bits(choices):
            child = domains.copy()
            for u in bits(neighbors):
                child[u] &= target[x]
                if not child[u]:
                    break
            else:
                answer[v] = x
                if visit(rest, child, max(used, x + 1)):
                    return True
        return False

    return answer if visit(active, [(1 << t) - 1] * n, 0) else None


def coloring(n, row, q, active=None):
    full = (1 << q) - 1
    clique = tuple(full ^ (1 << i) for i in range(q))
    return mapping(n, row, clique, active, interchangeable=True)


# Row j of a code is the bit mask of neighbors of j with index < j.
# The unique representative is the lexicographically greatest row tuple.
def extend(adj, r):
    j = len(adj)
    return tuple(a | (((r >> i) & 1) << j) for i, a in enumerate(adj)) + (r,)


def possible_last(code, r):
    # Moving the new vertex into position j must not improve row j.
    return all((r & ((1 << j) - 1)) <= x for j, x in enumerate(code))


def canonical(adj, code):
    n = len(adj)
    opened, closed = {}, {}
    for i, a in enumerate(adj):
        tick()
        b = 1 << i
        opened[a] = opened.get(a, 0) | b
        closed[a | b] = closed.get(a | b, 0) | b
    twins = [opened[a] | closed[a | (1 << i)] for i, a in enumerate(adj)]

    def larger(left, j, scores):
        tick()
        tied = 0
        for v in bits(left):
            if scores[v] > code[j]:
                return True
            if scores[v] == code[j]:
                tied |= 1 << v
        if j + 1 == n:
            return False
        while tied:
            tick()
            b = tied & -tied
            v = b.bit_length() - 1
            # Swapping two remaining twins fixes the chosen prefix.
            tied &= ~twins[v]
            rest = left ^ b
            child = scores.copy()
            for w in bits(adj[v] & rest):
                child[w] |= 1 << j
            if larger(rest, j + 1, child):
                return True
        return False

    return not larger((1 << n) - 1, 0, [0] * n)


def connected_graphs(n):
    # Every prefix of a greatest code is itself greatest. In a connected
    # graph its next row cannot be zero: a vertex touching the prefix wins.
    def grow(adj, code):
        tick()
        if len(adj) == n:
            yield adj, code
            return
        for r in range(1, 1 << len(adj)):
            tick()
            if possible_last(code, r):
                child, key = extend(adj, r), code + (r,)
                if canonical(child, key):
                    yield from grow(child, key)

    yield from grow((0,), (0,))


# Strict domain: include the zero-vertex graph, with chi=0 (zero colors
# suffice). Its product is empty. Otherwise projection gives the upper bound.
# For min chi=1 the product is nonempty; for min chi=2 it contains an edge.
# For min chi=3 both factors have odd cycles. Traversing them simultaneously
# for the product of their lengths gives an odd closed walk in the product.
#
# Any remaining counterexample with q=min(chi)-1 restricts in EACH factor to
# an induced, vertex-minimal non-q-colorable graph. The product coloring
# restricts too. Each such factor has chi=q+1 (give a deleted vertex a fresh
# color), is connected, and has minimum degree >=q. Isomorphic factors cannot
# refute the claim (diagonal). Nor can a reduced factor K_(q+1): the other
# factor maps to it by coloring and hence embeds in the product by its graph.
def candidates(n):
    if n < 5:
        return
    old = (1 << (n - 1)) - 1
    for adj, code in connected_graphs(n - 1):
        tick()
        degrees = [pop(a) for a in adj]
        d = min(degrees)
        if d < 2 or d == n - 2:
            continue  # A complete parent can only gain chi by becoming complete.

        # On deleting the last vertex of a candidate, chi must be exactly q.
        # Also q <= d+1 since every old degree increases by at most one.
        for q in range(2, d + 2):
            tick()
            upper = coloring(n - 1, adj.__getitem__, q)
            if upper is not None:
                break
        else:
            continue
        if q < 3:
            continue

        must, banned = 0, 0
        classes = [0] * q
        for u, a in enumerate(adj):
            tick()
            b = 1 << u
            classes[upper[u]] |= b
            if degrees[u] < q:
                must |= b
            # A critical graph cannot have N(u) contained in N(v) for
            # distinct nonneighbors: after deleting u, copy v's color.
            for v in bits(old & ~(a | b)):
                if not (a & ~adj[v]):
                    must |= b
                    banned |= 1 << v
        if must & banned:
            continue

        for r in range(1, old + 1):
            tick()
            if (r & must) != must or r & banned or pop(r) < q:
                continue
            if any(not (r & c) for c in classes) or not possible_last(code, r):
                continue
            if any(not (adj[u] & ~r) or not (r & ~adj[u])
                   for u in bits(old & ~r)):
                continue
            child, key = extend(adj, r), code + (r,)
            if coloring(n, child.__getitem__, q) is not None:
                continue
            if not canonical(child, key):
                continue
            full = (1 << n) - 1
            for v in range(n - 1):
                tick()
                if coloring(n, child.__getitem__, q, full ^ (1 << v)) is None:
                    break
            else:
                yield Factor((n, key), child, q, tuple(upper) + (q,))


def earlier(g, cache, overflow):
    for h in cache:
        tick()
        yield h
    if overflow:
        # The cache is a fixed prefix, never an expanding graph catalogue.
        cutoff = cache[-1].key
        for n in range(cutoff[0], g.key[0] + 1):
            tick()
            for h in candidates(n):
                tick()
                if h.key >= g.key:
                    return
                if h.key > cutoff:
                    yield h


def product_test(g, h):
    a, b = g.adj, h.adj
    # A homomorphism in either direction embeds its source in the product.
    if mapping(len(a), a.__getitem__, b) is not None:
        return None
    if mapping(len(b), b.__getitem__, a) is not None:
        return None
    m = len(b)

    def row(i):
        u, v = divmod(i, m)
        result = 0
        for w in bits(a[u]):
            result |= b[v] << (w * m)
        return result

    return coloring(len(a) * m, row, g.q)


def explicit(f):
    edges = []
    for v, a in enumerate(f.adj):
        tick()
        for u in bits(a & ((1 << v) - 1)):
            edges.append([u, v])
    return {"n": len(f.adj), "edges": edges, "k_coloring": list(f.upper)}


def verify_factor(graph, k):
    # Independent exhaustive proof on the explicit edge list, not the
    # homomorphism solver. Partition all q^n labeled assignments according
    # to their first monochromatic edge, ordered by (larger, smaller) end.
    q, n = k - 1, graph["n"]
    edges, upper = graph["edges"], graph["k_coloring"]
    if len(upper) != n or any(type(c) is not int or not 0 <= c < k for c in upper):
        raise ValueError("invalid factor color range")
    before = [[] for _ in range(n)]
    previous = (-1, -1)
    for i, (u, v) in enumerate(edges):
        tick()
        if not (0 <= u < v < n) or (v, u) <= previous:
            raise ValueError("invalid or duplicate factor edge")
        previous = (v, u)
        if upper[u] == upper[v]:
            raise ValueError("invalid factor upper bound")
        before[v].append((u, i))

    counts = [0] * len(edges)
    assignment = [-1] * n
    powers = [q ** j for j in range(n + 1)]

    def count(v, used, weight):
        tick()
        if v == n:
            raise ValueError("a factor has a proper (k-1)-coloring")
        for c in range(min(q, used + 1)):
            tick()
            # The first use of a new color represents q-used labeled choices.
            w = weight * (q - used) if c == used else weight
            for u, i in before[v]:
                tick()
                if assignment[u] == c:
                    counts[i] += w * powers[n - v - 1]
                    break
            else:
                assignment[v] = c
                count(v + 1, max(used, c + 1), w)

    count(0, 0, 1)
    if sum(counts) != powers[n]:
        raise ValueError("incomplete noncolorability proof")
    graph["assignments_by_first_monochromatic_edge"] = counts


def verified_witness(g, h, colors):
    k = g.q + 1
    a, b = explicit(g), explicit(h)
    m = b["n"]
    if len(colors) != a["n"] * m:
        raise ValueError("wrong product coloring length")
    for c in colors:
        tick()
        if type(c) is not int or not 0 <= c < k - 1:
            raise ValueError("invalid product color")
    # Direct definition, independent of the product row generator: every
    # pair of undirected factor edges gives exactly these two product edges.
    for u, v in a["edges"]:
        tick()
        for x, y in b["edges"]:
            tick()
            if (colors[u * m + x] == colors[v * m + y] or
                    colors[u * m + y] == colors[v * m + x]):
                raise ValueError("monochromatic product edge")
    verify_factor(a, k)
    verify_factor(b, k)
    return {
        "G": a, "H": b, "k": k,
        "product_coloring_index_g_times_H_order_plus_h": colors,
        "factor_proof": (
            "For q=k-1 the entry at edge i counts labeled assignments whose "
            "first monochromatic edge is i in the supplied edge order; these "
            "disjoint counts sum to q^n in each factor."
        ),
    }


def run():
    global deadline
    done, last, verifying = 0, None, False
    cache, overflow = [], False

    def result(status, note, witness=None):
        checked = (
            "All unordered pairs with at most %d vertices per factor, including "
            "empty graphs, by critical-pair reduction; min chi <= 3 excluded "
            "at every order by the elementary product bounds." % done
        )
        if last is not None:
            checked += (
                " Beyond that, all distinct noncomplete vertex-critical pairs "
                "of equal chi >= 4 through (later key, earlier key) = %s "
                "inclusive in lexicographic order; a key is (order, greatest "
                "predecessor-mask tuple), with bit i denoting vertex i." % (last,)
            )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # The cited report gives no finite checked range to skip.
        for n in range(1, MAX_ORDER + 1):
            tick()
            for g in candidates(n):
                tick()
                for h in earlier(g, cache, overflow):
                    tick()
                    if g.q != h.q:
                        continue
                    colors = product_test(g, h)
                    if colors is not None:
                        verifying = True
                        deadline = HARD_END
                        witness = verified_witness(g, h, colors)
                        last = (g.key, h.key)
                        return result("counterexample", "Independent verification succeeded.", witness)
                    last = (g.key, h.key)
                if len(cache) < CACHE_LIMIT:
                    cache.append(g)
                else:
                    overflow = True
            done, last = n, None
        return result("none_found", "The order cap was reached without a counterexample.")
    except TimeUp:
        if verifying:
            return result("error", "Independent verification timed out, so no witness is reported.")
        return result("none_found", "The search deadline was reached without a verified counterexample.")
    except Exception as exc:
        return result("error", "Computation failed with %s: %s." % (type(exc).__name__, exc))


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":"), allow_nan=False))
```
