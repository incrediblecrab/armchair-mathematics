```python
import json
import re
from fractions import Fraction
from itertools import combinations, permutations, product

WITNESS = r'''{"k": 3, "r": [3, 2], "host_rule": "For every integer m>=1 use {0,1,2} x Z/mZ, with edges {(0,i),(1,j),(2,a*i+b*j mod m)} for all residues i,j.", "star_ab": [0, 0], "linear_ab": [1, 1]}'''


def link_cover_exponent(k):
    # Suppose each vertex has at most D outgoing neighbors, and within each
    # edge every vertex can point to another vertex of that edge. Enumerate
    # all local choices of one such arrow per vertex.
    vertices = range(k)
    orders = tuple(permutations(vertices))
    choices = [[v for v in vertices if v != u] for u in vertices]

    # In a listing of an edge, starting or restarting costs at most n choices;
    # following an arrow costs at most D. There are only 2^(k-1) restart
    # patterns, so the worst minimum number of starts bounds the exponent of n.
    return max(
        min(
            1 + sum(arrow[u] != v for u, v in zip(order, order[1:]))
            for order in orders
        )
        for arrow in product(*choices)
    )


def check(w):
    k = w["k"]
    r = Fraction(*w["r"])
    if k != 3 or not 1 <= r <= Fraction(k, 2):
        return False, "The parameters do not give an admissible three-uniform instance."

    rule = re.fullmatch(
        r"For every integer m>=1 use \{(\d+(?:,\d+)*)\} x Z/mZ, "
        r"with edges \{\((\d+),i\),\((\d+),j\),\((\d+),a\*i\+b\*j mod m\)\} "
        r"for all residues i,j\.",
        w["host_rule"],
    )
    if rule is None:
        return False, "The host rule does not specify the affine family checked here."
    parts = set(map(int, rule.group(1).split(",")))
    tags = tuple(map(int, rule.groups()[1:]))
    if len(set(tags)) != k or not set(tags) <= parts:
        return False, "The edge template does not use three distinct declared parts."

    # Symbolic edge for every m: tag -> coefficient row acting on (i,j) mod m.
    i, j = (1, 0), (0, 1)
    hosts = []
    for key in ("star_ab", "linear_ab"):
        ab = w[key]
        if len(ab) != 2 or any(type(x) is not int for x in ab):
            return False, "The affine coefficients must be pairs of integers."
        hosts.append(dict(zip(tags, (i, j, tuple(ab)))))

    minors = [
        [abs(a*d - b*c) for (a, b), (c, d) in combinations(host.values(), 2)]
        for host in hosts
    ]
    # A determinant of +/-1 gives an integer inverse, valid modulo every m.
    # The tags distinguish the rows even in an unordered edge. One invertible
    # pair thus certifies m^2 distinct edges on len(parts)*m vertices.
    if not all(1 in ds for ds in minors):
        return False, "The pair projections do not certify distinct edges for all indices."
    dense_degree = len(i)

    if not any((0, 0) in host.values() for host in hosts):
        return False, "No host family has a certified vertex common to every edge."
    if not any(all(d == 1 for d in ds) for ds in minors):
        return False, "No host family certifies that two distinct edges share at most one vertex."

    # Both properties are inherited by injective edge maps. If F lacks either,
    # an entire dense family avoids F. Otherwise, for t >= 1 edges, deleting
    # a common center leaves t disjoint pairs, apart from isolated vertices.
    #
    # For n >= |V(F)|, a matching of size t in any vertex link embeds F:
    # use that vertex as center and place isolates on unused vertices.
    # Hence in an F-free host, a maximal matching in each link has size < t.
    # Its endpoints meet every link edge (otherwise the matching extends).
    # Point each vertex to those endpoints: D <= 2(t-1), independent of n,
    # and every vertex of every triple has an outgoing neighbor in the triple.
    sparse_degree = link_cover_exponent(k)
    target = k - r
    if not sparse_degree < target < dense_degree:
        return False, "The dense lower bound and the link-cover upper bound do not exclude the target exponent."

    p = len(parts)
    sparse_bound = "n" if sparse_degree == 1 else f"n^{sparse_degree}"
    return True, (
        f"At k={k} and r={r}, every F with edges either has F-free hosts with "
        f"n^{dense_degree}/{p**dense_degree} edges at n={p}m or has extremal "
        f"number O({sparse_bound}), ruling out exponent {target}, while an "
        "edgeless F embeds in every sufficiently large host."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
