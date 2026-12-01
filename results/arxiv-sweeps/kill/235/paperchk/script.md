```python
# Fang and Huang, arXiv:2611.27793v1, Section 7:
# Question 7.1. For a connected graph H, is it true that the maximum density of an H-intersecting family
# of graphs on vertex set [n] for every n ≥ |V (H)| is precisely 2−e(H) , if and only if H is vertex-transitive?
#
# Section 1:
# Given a fixed graph
# H, we say that a family G of graphs on [n] is H-intersecting, if for every two graphs G1 , G2 ∈ G, G1 ∩ G2
# contains a copy of H.
#
# One might even be tempted to conjecture that regardless of
#                                                                                                       n
# whether H is complete, the maximum size of an H-intersecting family G of graphs on [n] is always 2( 2 )−e(H)
#                                                                     n
# as long as n ≥ |V (H)|, or equivalently, the maximum density |G|/2( 2 ) of such a family is 2−e(H) .
#
# Section 2: “Given a vertex set V , let KV be the complete graph on the vertex set V .”
# The graph domain there is “all spanning subgraphs G of KV”.
# In the supplied text's flattened typography, 2−e(H) denotes 2**(-e(H)),
# and the density denominator is 2**binom(n,2).

import json
from math import comb

import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


PAPER_STATEMENT = """Question 7.1. For a connected graph H, is it true that the maximum density of an H-intersecting family
of graphs on vertex set [n] for every n ≥ |V (H)| is precisely 2−e(H) , if and only if H is vertex-transitive?"""

WITNESS = r'''{
  "n": 14,
  "H": {"order": 14, "edges": [
    [1,4],[1,5],[1,6],[1,7],[1,8],[1,9],[1,10],[1,11],[1,12],[1,14],
    [2,3],[2,5],[2,6],[2,7],[2,8],[2,9],[2,10],[2,11],[2,12],[2,13],
    [3,6],[3,7],[3,8],[3,9],[3,10],[3,11],[3,12],[3,13],[3,14],
    [4,5],[4,7],[4,8],[4,9],[4,10],[4,11],[4,12],[4,13],[4,14],
    [5,8],[5,9],[5,10],[5,11],[5,12],[5,13],[5,14],
    [6,7],[6,9],[6,10],[6,11],[6,12],[6,13],[6,14],
    [7,10],[7,11],[7,12],[7,13],[7,14],
    [8,9],[8,11],[8,12],[8,13],[8,14],
    [9,12],[9,13],[9,14],[10,11],[10,13],[10,14],[11,14],[12,13]
  ]},
  "family": "All graphs on {1,...,n} whose missing edges form a matching, including the empty matching.",
  "family_size": 2390480,
  "canonical_size": 2097152
}'''


def matching_count(n):
    # The last vertex is unmatched or has one of k-1 possible partners.
    counts = [1] * (n + 1)
    for k in range(2, n + 1):
        counts[k] = counts[k - 1] + (k - 1) * counts[k - 2]
    return counts[n]


def partitions(total, least=1):
    if total == 0:
        yield ()
        return
    for first in range(least, total + 1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def missing_union_types(n):
    # Extend each missing matching to a maximum one by pairing unused vertices.
    # This can only shrink the intersection, and the extended pair is itself
    # in the family. Thus testing maximum matchings is necessary and sufficient.
    #
    # Their union consists of shared single edges and alternating even cycles.
    # For odd n there is also one odd-order path between the unmatched vertices
    # (a singleton if they coincide). Conversely, alternating the edges of each
    # cycle/path and taking each shared edge twice realizes every listed type.
    for sizes in partitions(n):
        if sum(s % 2 for s in sizes) != n % 2:
            continue
        union = nx.empty_graph(range(1, n + 1))
        first = 1
        for size in sizes:
            stop = first + size
            nx.add_path(union, range(first, stop))
            if size > 2 and size % 2 == 0:
                union.add_edge(stop - 1, first)
            first = stop
        yield sizes, union


def decide(w):
    n, order = w["n"], w["H"]["order"]
    if order < 1 or n < order:
        return False, "The witness needs a connected H with n at least its order."

    h = nx.empty_graph(range(1, order + 1))
    for u, v in w["H"]["edges"]:
        if u == v or u not in h or v not in h:
            return False, "The edge list does not define a simple graph on the declared vertex set."
        h.add_edge(u, v)
    if not nx.is_connected(h):
        return False, "H is not connected."

    orbit = {p[1] for p in GraphMatcher(h, h).isomorphisms_iter()}
    if orbit != set(h):
        return False, (
            "H is not vertex-transitive; a family exceeding the proposed density "
            "at one order would not refute the converse direction."
        )

    if w["family"] != (
        "All graphs on {1,...,n} whose missing edges form a matching, "
        "including the empty matching."
    ):
        raise ValueError("Unrecognized family description")

    # Compare counts over the common denominator, ignoring both claimed sizes.
    size = matching_count(n)
    canonical = 1 << (comb(n, 2) - h.number_of_edges())
    if size <= canonical:
        return False, f"The computed family size {size} does not exceed {canonical}."

    # The intersection is K_n minus the union U of missing edges. After padding
    # H with isolates, a copy in the intersection is a permutation taking H
    # off U. Its inverse embeds U in the padded complement, not necessarily
    # as an induced subgraph.
    padded = h.copy()
    padded.add_nodes_from(range(order + 1, n + 1))
    host = nx.complement(padded)
    checked = 0
    for sizes, union in missing_union_types(n):
        if not GraphMatcher(host, union).subgraph_is_monomorphic():
            return False, (
                f"Two maximum missing matchings with union component orders {sizes} "
                "give an intersection containing no copy of H."
            )
        checked += 1

    return True, (
        f"H is connected and vertex-transitive, and all {checked} union types of two "
        "maximum missing matchings leave a copy of H, so the family is H-intersecting. "
        f"At n={n} its {size} members exceed the {canonical} at the proposed density."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
