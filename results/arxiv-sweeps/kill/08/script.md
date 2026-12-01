```python
import time

START = time.monotonic()
SEARCH_STOP = START + 865
VERIFY_STOP = START + 885

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


class SearchTimeout(Exception):
    pass


def poll(verifying=False):
    if time.monotonic() >= (VERIFY_STOP if verifying else SEARCH_STOP):
        if verifying:
            raise RuntimeError("independent verification exceeded its time budget")
        raise SearchTimeout


def graph_from_word(word):
    # Each opening parenthesis creates a new vertex attached to its parent.
    graph, stack = [], []
    for token in word:
        if token == "(":
            v = len(graph)
            if v and not stack:
                raise ValueError("multiple roots in tree word")
            graph.append([])
            if stack:
                u = stack[-1]
                graph[u].append(v)
                graph[v].append(u)
            stack.append(v)
        elif token == ")" and stack:
            stack.pop()
        else:
            raise ValueError("invalid tree word")
    if stack or not graph:
        raise ValueError("incomplete tree word")
    return graph


def rooted_word(graph, u, parent):
    return "(" + "".join(sorted(
        rooted_word(graph, v, u) for v in graph[u] if v != parent
    )) + ")"


def free_word(graph):
    # Isomorphisms preserve the one or two centers left by leaf stripping.
    degree = [len(row) for row in graph]
    leaves = [v for v, d in enumerate(degree) if d <= 1]
    remaining = len(graph)
    while remaining > 2:
        remaining -= len(leaves)
        new = []
        for u in leaves:
            for v in graph[u]:
                degree[v] -= 1
                if degree[v] == 1:
                    new.append(v)
        leaves = new
    return min(rooted_word(graph, v, -1) for v in leaves)


def base_trees():
    # Removing a leaf from any tree gives a tree in the preceding layer.
    layer = {"()"}
    for n in range(2, 11):
        new = set()
        for word in layer:
            poll()
            graph = graph_from_word(word)
            for u in range(n - 1):
                graph[u].append(n - 1)
                graph.append([u])
                new.add(free_word(graph))
                graph.pop()
                graph[u].pop()
        layer = new
    if len(layer) != 106:
        raise RuntimeError("incorrect number of unlabeled 10-vertex trees")
    return sorted(layer)


@lru_cache(maxsize=8192)
def children(word):
    parts = []
    start, depth = 1, 0
    for i in range(1, len(word) - 1):
        depth += 1 if word[i] == "(" else -1
        if depth == 0:
            parts.append(word[start:i + 1])
            start = i + 1
    return tuple(parts)


def subdivide(base, lengths):
    lengths = iter(lengths)

    def visit(word):
        parts = []
        for child in children(word):
            extra = next(lengths) - 1
            parts.append("(" * extra + visit(child) + ")" * extra)
        return "(" + "".join(sorted(parts)) + ")"

    return visit(base)


def candidates(n, bases):
    # A subdivision has 1 + sum(lengths) vertices.
    patterns = [p for p in product((2, 3, 4), repeat=9) if 1 + sum(p) == n]
    rooted = set()
    for base in bases:
        for lengths in patterns:
            poll()
            rooted.add(subdivide(base, lengths))

    distinct = set()
    for word in rooted:
        poll()
        distinct.add(free_word(graph_from_word(word)))
    return sorted(distinct)


# A q-polynomial is stored as its exact value at q = 2**BITS. Each final
# coefficient is at most the total number of proper colorings, 4*3**(n-1),
# so its binary digits occupy a separate BITS-wide block for every n <= 30.
BITS = (4 * 3**29).bit_length()
PALETTES = tuple(s for k in (2, 3, 4) for s in combinations(range(4), k))


@lru_cache(maxsize=32768)
def palette_ways(word, palette):
    ways = [1] * len(palette)
    for child in children(word):
        sub = palette_ways(child, palette)
        total = sum(sub)
        for i, same_color in enumerate(sub):
            ways[i] *= total - same_color
    return tuple(x << (BITS * color) for x, color in zip(ways, palette))


def signature(word):
    sums = [0] * 5
    for palette in PALETTES:
        sums[len(palette)] += sum(palette_ways(word, palette))

    # Every coloring uses at least two colors. A two-color coloring occurs
    # in two three-color palettes; a three-color coloring occurs in just one.
    exactly_two = sums[2]
    exactly_three = sums[3] - 2 * exactly_two
    exactly_four = sums[4] - exactly_three - exactly_two
    return exactly_two, exactly_three, exactly_four


def definition_table(graph):
    # Independent verifier: explicitly track (used-color mask, weight)
    # for each root color, with ordinary integer counts and no packing.
    def visit(u, parent):
        poll(verifying=True)
        rows = [{(1 << c, c): 1} for c in range(4)]
        for v in graph[u]:
            if v == parent:
                continue
            child = visit(v, u)
            for c in range(4):
                allowed = Counter()
                for d in range(4):
                    if d != c:
                        allowed.update(child[d])

                joined = {}
                for (mask, weight), count in rows[c].items():
                    poll(verifying=True)
                    for (m, w), k in allowed.items():
                        key = (mask | m, weight + w)
                        joined[key] = joined.get(key, 0) + count * k
                rows[c] = joined
        return rows

    table = Counter()
    for row in visit(0, -1):
        for (mask, weight), count in row.items():
            table[weight, bin(mask).count("1")] += count
    return table


def verify(n, first, second):
    a, b = graph_from_word(first), graph_from_word(second)
    if len(a) != n or len(b) != n:
        raise RuntimeError("witness has the wrong order")

    # Independent of the center choice: an isomorphism must map vertex 0
    # of a to some vertex of b with exactly the same rooted subtree type.
    def shape(graph, u, parent):
        return tuple(sorted(shape(graph, v, u) for v in graph[u] if v != parent))

    target = shape(a, 0, -1)
    if any(shape(b, v, -1) == target for v in range(n)):
        raise RuntimeError("candidate witnesses are isomorphic")

    left, right = definition_table(a), definition_table(b)
    if left != right or sum(left.values()) != 4 * 3**(n - 1):
        raise RuntimeError("candidate failed the direct coloring-table check")

    def edges(graph):
        return [[u, v] for u, row in enumerate(graph) for v in row if u < v]

    return {"n": n, "T_edges": edges(a), "U_edges": edges(b)}


def search_order(n, bases, progress):
    words = candidates(n, bases)
    progress[n][1] = len(words)
    groups = {}
    for i, word in enumerate(words, 1):
        poll()
        key = signature(word)
        other = groups.get(key)
        if other is not None:
            witness = verify(n, other, word)
            progress[n][0] = i
            return witness
        groups[key] = word
        progress[n][0] = i
    return None


def main():
    progress = {n: [0, None] for n in range(26, 31)}
    status, witness = "none_found", None
    note = "No collision occurred in the enumerated subdivision family."
    try:
        bases = base_trees()
        # Different orders cannot collide: B_4(T;1,1) = 4*3**(n-1).
        for n in progress:
            witness = search_order(n, bases, progress)
            if witness is not None:
                status = "counterexample"
                note = "The two nonisomorphic trees have independently verified identical coloring tables."
                break
    except SearchTimeout:
        note = "The time cutoff was reached without a collision in the checked prefixes."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search failed ({type(exc).__name__}: {exc})."

    counts = "; ".join(
        f"n={n}: first {done}" + (f" of {total}" if total is not None else "")
        for n, (done, total) in progress.items()
    )
    checked = (
        "Distinct subdivisions of all unlabeled 10-vertex trees with edge lengths "
        "in {2,3,4}, ordered within each n lexicographically by sorted-child "
        "parenthesis word minimized over tree centers; " + counts
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
