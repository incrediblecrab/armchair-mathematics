```python
import json
from itertools import combinations, permutations

WITNESS = r'''{
  "vertices": 18,
  "edges": [[0, 8], [0, 9], [0, 16], [1, 6], [1, 9], [1, 12], [2, 4], [2, 6], [2, 8], [3, 4], [3, 5], [3, 7], [4, 9], [5, 8], [5, 15], [6, 7], [7, 17], [10, 14], [10, 15], [10, 17], [11, 13], [11, 15], [11, 16], [12, 13], [12, 14], [13, 17], [14, 16]],
  "perfect_matchings_by_zero_based_edge_id": [[0, 4, 6, 10, 15, 18, 22, 24, 25], [0, 5, 7, 11, 12, 14, 19, 20, 26], [1, 3, 8, 9, 14, 16, 17, 22, 23], [2, 5, 7, 11, 12, 13, 17, 21, 25]],
  "unsat_certificate": {
    "format": "Base64 of zlib-compressed preorder bytes: start all edge domains at 0..17; at each node enforce local star-bijection support to a fixed point; 0 requires contradiction, otherwise split input edge byte-1 over all surviving labels in ascending order.",
    "target_ids": "Lexicographic two-subsets except {1,2} are vertices 0..8; triangle vertices 9..11 attach to {3,4},{3,5},{4,5} respectively; index sorted endpoint pairs lexicographically from zero.",
    "data": "eJy1U8kOgyAQtUYzcO2l//+nJRNB3mwgaRODyCxvYXzt50HbVh5ecMuh7lyG1Clvu5BMCcF4rxEfg9X3fndUTX8Ixk14YUBH4KKVd0MpkMEgXCOhKWuejKx0KpE+sJmx0lPnmzIYL4fmKtjISorArMqBlU9ue95KQQfVQWk4KBrQ6xpwgWbWZMocF1DdhN015CK4zwM611gvKl/hpLvAXWYzZQLcVJtAbsYGpAZpDdyzegIcUyqH/rNNcircSrSev8v6qZipNYTkK6fVyOS2O7xc6rWRKLG4CDsIf8UO3NHzdwEG79SXkNKxJsBMlhxPg7fFBv6nxwK+8QAVgA=="
  }
}'''


def incidence(n, edges):
    stars = [[] for _ in range(n)]
    for eid, (u, v) in enumerate(edges):
        stars[u].append(eid)
        stars[v].append(eid)
    return stars


def find_bridge(edges, stars):
    for omitted, (start, goal) in enumerate(edges):
        seen = {start}
        stack = [start]
        while stack and goal not in seen:
            v = stack.pop()
            for eid in stars[v]:
                if eid == omitted:
                    continue
                a, b = edges[eid]
                w = b if v == a else a
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if goal not in seen:
            return omitted
    return None


def has_matching_cover(edges, stars, proposed):
    def perfect_matchings(unmatched):
        if not unmatched:
            yield frozenset()
            return
        v = min(unmatched)
        for eid in stars[v]:
            a, b = edges[eid]
            if a in unmatched and b in unmatched:
                for rest in perfect_matchings(unmatched - {a, b}):
                    yield rest | {eid}

    perfect = set(perfect_matchings(set(range(len(stars)))))
    all_edges = frozenset(range(len(edges)))
    given = [frozenset(ids) for ids in proposed]
    if (len(given) <= 4
            and all(len(p) == len(ids) and p in perfect
                    for p, ids in zip(given, proposed))
            and frozenset().union(*given) == all_edges):
        return True

    # An invalid proposed cover would not rule out a different cover.
    def covers(left, slots):
        if not left:
            return True
        if not slots:
            return False
        eid = min(left)
        return any(covers(left - p, slots - 1) for p in perfect if eid in p)

    return covers(all_edges, 4)


def build_p12():
    pairs = [frozenset(p) for p in combinations(range(1, 6), 2)]
    removed = pairs.pop(0)
    n = len(pairs)
    edges = [(i, j) for i, j in combinations(range(n), 2)
             if pairs[i].isdisjoint(pairs[j])]
    neighbors = [i for i, p in enumerate(pairs) if p.isdisjoint(removed)]
    triangle = range(n, n + 3)
    edges.extend(combinations(triangle, 2))
    edges.extend(zip(neighbors, triangle))
    return len(edges), incidence(n + 3, edges)


def has_p12_coloring(stars, edge_count):
    # Search independently of both the serialized tree and its label numbering.
    label_count, target_stars = build_p12()
    triples = [(1 << a, 1 << b, 1 << c)
               for star in target_stars for a, b, c in permutations(star)]

    def search(domains):
        while True:
            changed = False
            for i, j, k in stars:
                di, dj, dk = domains[i], domains[j], domains[k]
                si = sj = sk = 0
                for a, b, c in triples:
                    if (a & di) and (b & dj) and (c & dk):
                        si |= a
                        sj |= b
                        sk |= c
                if not si:
                    return False
                if (si, sj, sk) != (di, dj, dk):
                    domains[i], domains[j], domains[k] = si, sj, sk
                    changed = True
            if not changed:
                break

        undecided = (i for i, d in enumerate(domains) if d & (d - 1))
        eid = min(undecided, key=lambda i: bin(domains[i]).count("1"),
                  default=None)
        if eid is None:
            # One label per input edge, and every star supports its triple.
            return True

        options = domains[eid]
        while options:
            label = options & -options
            child = domains.copy()
            child[eid] = label
            if search(child):
                return True
            options ^= label
        return False

    return search([(1 << label_count) - 1] * edge_count)


def check(witness):
    n, edges = witness["vertices"], witness["edges"]
    if type(n) is not int or n < 0:
        return False, "The vertex count is invalid."
    if any(len(edge) != 2 or any(type(v) is not int or not 0 <= v < n
                                 for v in edge) for edge in edges):
        return False, "An edge has invalid endpoints."
    if any(u == v for u, v in edges):
        return False, "The graph contains a loop."

    stars = incidence(n, edges)
    if any(len(star) != 3 for star in stars):
        return False, "The graph is not cubic."
    bridge = find_bridge(edges, stars)
    if bridge is not None:
        return False, f"Deleting edge {bridge} disconnects its endpoints."
    if not has_matching_cover(edges, stars,
                              witness["perfect_matchings_by_zero_based_edge_id"]):
        return False, "No family of at most four perfect matchings covers every edge."
    if has_p12_coloring(stars, len(edges)):
        return False, "The graph admits a P12-coloring."
    return True, "The graph satisfies every hypothesis, but exhaustive search rules out a P12-coloring."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
