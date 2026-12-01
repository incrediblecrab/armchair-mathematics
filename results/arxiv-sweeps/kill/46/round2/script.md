```python
import time

DEADLINE = time.monotonic() + 870

import json
from functools import lru_cache
from itertools import combinations
from math import comb


class DeadlineReached(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


# Consecutive bags of a path are completely joined. Distinct bags have
# distance equal to their index difference; distances within a bag are 1
# for edges and 2 for nonedges. Thus three distinct bags never contribute.
#
# For a bag of size s, let q be the total size of its neighboring bags.
# If its internal graph has e edges and h induced three-vertex paths,
# its contribution (triples with at least two vertices here) is
#   C(s,3) - h + q*e + (n-s-q)*C(s,2).
#
# An internal graph maximizing h-q*e must be complete multipartite.
# Indeed, for nonadjacent x,y, consider the two alternatives of cloning x
# onto y or y onto x. Across the two alternatives, the edge counts and
# the counts of induced paths using at most one of x,y sum to their old
# doubled values. Paths using both previously numbered |N(x) intersect N(y)|;
# their new counts sum to deg(x)+deg(y). If the neighborhoods differ,
# one alternative strictly improves the objective. Hence at a maximum
# all nonadjacent pairs are twins, giving independent multipartite parts.
@lru_cache(maxsize=None)
def best_parts(s, q):
    # A part of size p contributes C(p,2)*(s-p) induced paths and
    # removes C(p,2) edges from the clique. Optimize over all partitions.
    gain = [comb(p, 2) * (s - p + q) for p in range(s + 1)]
    best = [(0, ())]
    for total in range(1, s + 1):
        poll()
        best.append(max(
            (gain[p] + best[total - p][0], (p,) + best[total - p][1])
            for p in range(1, total + 1)
        ))
    return best[s]


def minimum(n, d):
    def cost(left, s, right):
        gain, _ = best_parts(s, left + right)
        return comb(s, 3) + (n - s) * comb(s, 2) - gain

    # Internal bags need at least two vertices: deleting a singleton
    # would separate the ends. This condition also suffices, since after
    # any one deletion the surviving bags still form a connected chain.
    @lru_cache(maxsize=None)
    def suffix(left, s, bags_left, vertices_left):
        poll()
        if bags_left == 0:
            if vertices_left != 0:
                raise ValueError("unassigned vertices at the end of the path")
            return cost(left, s, 0), (s,)

        if bags_left == 1:
            choices = (vertices_left,)
        else:
            reserve = 2 * (bags_left - 2) + 1
            choices = range(2, vertices_left - reserve + 1)

        def extend(right):
            tail_cost, tail = suffix(s, right, bags_left - 1, vertices_left - right)
            return cost(left, s, right) + tail_cost, (s,) + tail

        return min(extend(right) for right in choices)

    max_first = n - (2 * (d - 1) + 1)
    score, sizes = min(suffix(0, s, d, n - s) for s in range(1, max_first + 1))
    suffix.cache_clear()
    padded = (0,) + sizes + (0,)
    bags = tuple(best_parts(s, padded[i] + padded[i + 2])[1]
                 for i, s in enumerate(sizes))
    return score, bags


def verify(bags):
    # Rebuild a literal simple graph; do not use the bag distance formula.
    labels = [(i, j) for i, bag in enumerate(bags)
              for j, size in enumerate(bag) for _ in range(size)]
    n = len(labels)
    if not 8 <= n <= 30:
        raise ValueError("rebuilt graph has inadmissible order")
    adj = [[] for _ in labels]
    for u, v in combinations(range(n), 2):
        poll()
        i, a = labels[u]
        j, b = labels[v]
        if abs(i - j) == 1 or (i == j and a != b):
            adj[u].append(v)
            adj[v].append(u)

    def bfs(start, deleted=None):
        dist = [-1] * n
        dist[start] = 0
        queue = [start]
        for u in queue:
            poll()
            for v in adj[u]:
                if v != deleted and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        return dist

    distances = [bfs(u) for u in range(n)]
    if any(-1 in row for row in distances):
        raise ValueError("rebuilt graph is disconnected")
    for deleted in range(n):
        if bfs(1 if deleted == 0 else 0, deleted).count(-1) != 1:
            raise ValueError("rebuilt graph has a cut vertex")
    diameter = max(map(max, distances))
    if diameter < 4:
        raise ValueError("rebuilt graph has inadmissible diameter")

    count = 0
    for u, v, w in combinations(range(n), 3):
        poll()
        a, b, c = sorted((distances[u][v], distances[u][w], distances[v][w]))
        count += a + b > c
    return n, diameter, count


def search():
    last = None

    def report(status, note, witness=None):
        prefix = ("no completed parameter pairs" if last is None
                  else f"all parameter pairs through {last} inclusive")
        checked = (
            f"{prefix} in lexicographic (n,d) order for 8<=n<=30 and "
            "4<=d<=floor(n/2); exact minimum for each pair over all paths "
            "of d+1 nonempty bags totaling n vertices, internal sizes >=2, "
            "arbitrary edges within bags, complete joins between consecutive "
            "bags, and no edges between other bags"
        )
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for n in range(8, 31):
            for d in range(4, n // 2 + 1):
                poll()
                score, bags = minimum(n, d)
                if verify(bags) != (n, d, score):
                    raise ValueError("direct verification disagrees with the minimum")
                if score < 2 * (n - 4):
                    last = (n, d)
                    return report("counterexample", "Direct verification confirms a strict violation.", {
                        "construction": "Complete multipartite bags with the listed part sizes, "
                                        "completely join consecutive bags, add no other edges.",
                        "bags": bags, "n": n, "diameter": d, "non_collinear_triples": score,
                    })
                if (n, d) == (8, 4) and score != 8:
                    raise ValueError("the eight-vertex sharp check failed")
                last = (n, d)
        return report("none_found", "The eight-vertex cloned path attains equality, and no searched graph violates the bound.")
    except DeadlineReached:
        return report("none_found", "The time limit stopped the search before all parameter pairs were completed.")
    except (ValueError, ArithmeticError, RuntimeError) as exc:
        return report("error", f"Search failed: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
