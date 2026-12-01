```python
import time

DEADLINE = time.monotonic() + 875  # Reserve time for unwinding and JSON output.

import json
from itertools import combinations, combinations_with_replacement, product


class BudgetExpired(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise BudgetExpired


size = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def edge_sets(m, complete=False):
    edges = tuple(combinations(range(m), 2))
    if complete:
        yield edges
    else:
        for count in range(len(edges) + 1):
            yield from combinations(edges, count)


def extend_graph(graph, rows, internal):
    """Add vertices with given old-vertex neighborhoods and internal edges."""
    offset = len(graph)
    result = list(graph) + list(rows)
    for i, row in enumerate(rows, offset):
        for j in indices(row):
            result[j] |= 1 << i
    for i, j in internal:
        result[offset + i] |= 1 << (offset + j)
        result[offset + j] |= 1 << (offset + i)
    return result


def maximal_cliques(graph):
    cliques = [0]
    for i, neighbors in enumerate(graph):
        cliques += [c | (1 << i) for c in cliques if c & neighbors == c]
    return [c for c in cliques if not any(c & row == c for row in graph)]


def wings(core, s, m, d):
    """Possible blocks of m common neighbors of the distinguished s-clique."""
    h = len(core)
    distinguished = (1 << s) - 1
    # When m == d-s, purity forces the whole block to be a clique.
    for edges in edge_sets(m, complete=(m == d - s)):
        for rows in combinations_with_replacement(range(1 << (h - s)), m):
            poll()
            graph = extend_graph(core, [distinguished | (r << s) for r in rows], edges)
            maximal = maximal_cliques(graph)
            side = tuple(f for f in maximal if f >> h)
            if any(size(f) != d for f in side):
                continue

            # For each z in the distinguished clique, its selected star covers
            # edges from z to BOTH blocks. On a dual path leaving this block,
            # the last facet meeting it shares a neutral (d-1)-ridge containing
            # z with the next facet. It therefore has exactly one block vertex.
            exits = 0
            for f in side:
                if size(f >> h) == 1:
                    exits |= f
            if exits & distinguished == distinguished:
                yield side, frozenset(f for f in maximal if not f >> h)


def candidates(n, d):
    # Take an inclusion-maximal face S with disconnected completion star.
    # Facets containing S and sharing any vertex outside S lie in the same
    # component, by maximality of S. Thus common neighbors outside S split
    # into two nonempty anticomplete blocks, each of size at least d-|S|.
    # |S|=0,1 are impossible: vertex/edge coverage makes the selected star
    # meet both blocks, contradicting its connectivity. Ridges are never bad.
    for s in range(2, d - 1):
        r = d - s
        S = (1 << s) - 1
        base = [S ^ (1 << i) for i in range(s)]
        for q in range(n - s - 2 * r + 1):
            h = s + q
            core_mask = (1 << h) - 1
            # The q neutral vertices outside S each miss at least one vertex
            # of S. Sort their neighborhoods to remove redundant labelings.
            for rows in combinations_with_replacement(range(S), q):
                for internal in edge_sets(q):
                    poll()
                    core = extend_graph(base, rows, internal)
                    maximal = maximal_cliques(core)
                    if any(size(f) > d for f in maximal):
                        continue
                    ridge_cover = 0
                    for f in maximal:
                        if size(f) >= d - 1:
                            ridge_cover |= f
                    if ridge_cover & S != S:
                        continue

                    for a in range(r, (n - h) // 2 + 1):
                        b = n - h - a
                        left = list(wings(core, s, a, d))
                        if not left:
                            continue
                        if a == b:
                            pairs = combinations_with_replacement(left, 2)
                        else:
                            pairs = product(left, wings(core, s, b, d))
                        for (af, ac), (bf, bc) in pairs:
                            poll()
                            # No cross-block edges: a neutral clique survives
                            # as maximal precisely when maximal on both sides.
                            neutral = ac & bc
                            if any(size(f) != d for f in neutral):
                                continue
                            shifted = tuple((f & core_mask) | ((f & ~core_mask) << a)
                                            for f in bf)
                            yield af + shifted + tuple(sorted(neutral)), S


def normal_subfamily(facets, d, k):
    stars = {}
    dual = []
    for i, f in enumerate(facets):
        bit = 1 << i
        t = f
        while True:
            stars[t] = stars.get(t, 0) | bit
            if not t:
                break
            t = (t - 1) & f
        dual.append(sum(1 << j for j, g in enumerate(facets)
                        if size(f & g) == d - 1))

    # Covering these cliques preserves the graph and is equivalent to the
    # minimal-nonface condition: a missing clique contains a minimal nonface.
    required = {star for t, star in stars.items() if size(t) <= d - k}
    tests = sorted({star for t, star in stars.items() if size(t) <= d - 2},
                   key=lambda x: (size(x), x))
    visited = set()

    def solve(live):
        poll()
        if live in visited or any(not (live & star) for star in required):
            return 0
        visited.add(live)
        for star in tests:
            group = live & star
            if not (group & (group - 1)):
                continue
            todo = reached = group & -group
            while todo:
                bit = todo & -todo
                new = dual[bit.bit_length() - 1] & group & ~reached
                reached |= new
                todo = (todo ^ bit) | new
            if reached != group:
                # Deletions cannot connect components. Every normal subfamily
                # omits this component or omits all the other components.
                return solve(live & ~(group ^ reached)) or solve(live & ~reached)
        return live

    answer = solve((1 << len(facets)) - 1)
    return [facets[i] for i in indices(answer)] if answer else None


def verify(n, d, k, encoded, bad_mask):
    """Rebuild from the selected facets only, using sets instead of bit graphs."""
    vertices = frozenset(range(n))

    def decode(mask):
        return frozenset(v for v in vertices if mask & (1 << v))

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    family = {decode(mask) for mask in encoded}
    bad = decode(bad_mask)
    require(2 <= k <= d - 2, "invalid parameters")
    require(len(family) == len(encoded) and all(len(f) == d for f in family),
            "invalid facets")
    require(frozenset().union(*family) == vertices, "uncovered vertex")
    faces = {frozenset(t) for f in family for j in range(d + 1)
             for t in combinations(f, j)}

    def components(facets, face):
        rest = {f for f in facets if face <= f}
        groups = []
        while rest:
            stack = [rest.pop()]
            group = set(stack)
            while stack:
                f = stack.pop()
                adjacent = {g for g in rest if len(f & g) == d - 1}
                rest -= adjacent
                group.update(adjacent)
                stack.extend(adjacent)
            groups.append(group)
        return groups

    for face in faces:
        poll()
        require(len(components(family, face)) == 1, "selected star disconnected")
    for j in range(3, d - k + 1):
        for t in combinations(range(n), j):
            f = frozenset(t)
            require(f in faces or any(f - {v} not in faces for v in f),
                    "forbidden minimal nonface")

    cliques = set()
    for j in range(n + 1):
        poll()
        for t in combinations(range(n), j):
            if all(frozenset(edge) in faces for edge in combinations(t, 2)):
                cliques.add(frozenset(t))
    completion = {f for f in cliques
                  if not any(f | {v} in cliques for v in vertices - f)}
    require(all(len(f) == d for f in completion), "completion not pure")
    groups = components(completion, bad)
    require(bad in cliques and len(groups) >= 2, "claimed bad star not disconnected")
    return {
        "n": n, "d": d, "k": k, "vertices": sorted(vertices),
        "facets": sorted(sorted(f) for f in family),
        "disconnected_face": sorted(bad),
        "completion_star_components": sorted(sorted(sorted(f) for f in g) for g in groups),
    }


def main():
    cases = sorted(((n, d, k) for d in range(4, 7) for n in range(d + 1, 11)
                    for k in range(2, d - 1)), key=lambda t: (t[0] - t[1], t[0], t[2]))
    complete = decided = 0
    current = witness = None
    status = "none_found"
    note = "No counterexample exists in the completed range."
    try:
        for current in cases:
            n, d, k = current
            decided = 0
            for facets, bad in candidates(n, d):
                selected = normal_subfamily(facets, d, k)
                if selected is not None:
                    witness = verify(n, d, k, selected, bad)
                    decided += 1
                    status = "counterexample"
                    note = "The selected complex is normal but the listed completion star is disconnected."
                    break
                decided += 1
            if witness is not None:
                break
            complete += 1
            current = None
    except BudgetExpired:
        note = "The time reserve was reached without a verified witness in the decided prefix."
    except Exception as exc:
        status = "error"
        note = f"Search or independent verification failed with {type(exc).__name__}: {exc}."

    checked = (f"First {complete} of {len(cases)} triples (n,d,k) exhaustively decided for "
               "4<=d<=6, d+1<=n<=10, 2<=k<=d-2, ordered by (n-d,n,k)")
    if current is not None:
        checked += (f"; at {current}, first {decided} pure marked completions yielded by "
                    "candidates(n,d) decided in generator order, including label repetitions")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
