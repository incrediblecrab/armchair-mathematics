```python
import time

START = time.monotonic()
SEARCH_END = START + 810
VERIFY_END = START + 880

import json
from bisect import bisect_right


class Cutoff(Exception):
    pass


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise Cutoff


class TreeCatalog:
    """Enumerate unlabelled trees by their centroid or unordered centroid pair."""

    def __init__(self, deadline, skeletons_only=False):
        self.deadline = deadline
        self.skeletons_only = skeletons_only
        self.shapes = []
        self.sizes = []
        self.end = [0]  # end[k] counts rooted shapes of size at most k

    def bags(self, total, hi):
        # Multisets of rooted limbs, in nonincreasing shape-ID order.
        if total == 0:
            yield ()
            return
        hi = bisect_right(self.sizes, total, 0, hi)
        for i in range(hi - 1, -1, -1):
            for rest in self.bags(total - self.sizes[i], i + 1):
                yield (i,) + rest

    def join(self, bag):
        # In preorder, encode each nonroot vertex by its index minus its parent's.
        gaps = []
        for i in bag:
            gaps.append(len(gaps) + 1)
            gaps.extend(self.shapes[i])
        return tuple(gaps)

    def prepare(self, limit):
        while len(self.end) <= limit:
            k = len(self.end)
            for bag in self.bags(k - 1, self.end[-1]):
                check_time(self.deadline)
                # A limb root will have one additional edge to its parent.
                if self.skeletons_only and len(bag) == 1:
                    continue
                self.shapes.append(self.join(bag))
                self.sizes.append(k)
            self.end.append(len(self.shapes))

    def trees(self, n):
        h = n // 2
        self.prepare(h)
        # A unique centroid has all incident components strictly smaller than n/2.
        for bag in self.bags(n - 1, self.end[(n - 1) // 2]):
            check_time(self.deadline)
            if not self.skeletons_only or len(bag) != 2:
                yield self.join(bag)
        # Otherwise the centroid edge joins an unordered pair of equal-size limbs.
        if n % 2 == 0:
            lo, hi = self.end[h - 1], self.end[h]
            for j in range(lo, hi):
                right = (h,) + self.shapes[j]
                for i in range(lo, j + 1):
                    check_time(self.deadline)
                    yield self.shapes[i] + right


def score(gaps):
    n = len(gaps) + 1
    parent = [-1] + [v - gap for v, gap in enumerate(gaps, 1)]
    degree = [1] * n
    degree[0] = 0
    for v in range(1, n):
        degree[parent[v]] += 1

    size = [1] * n
    run = [0] * n
    segments = []
    root_sum = 0
    for v in range(n - 1, 0, -1):
        p = parent[v]
        root_sum += size[v]  # Each descendant's root path uses edge (p,v).
        size[p] += size[v]
        length = 1 + run[v]
        if degree[p] == 2:
            run[p] += length
        else:
            segments.append(length)
    if degree[0] == 2:
        segments.append(run[0])  # The two runs meet across the chosen root.

    # Rerooting over an edge shortens size[v] distances and lengthens the rest.
    size[0] = root_sum
    for v in range(1, n):
        size[v] = size[parent[v]] + n - 2 * size[v]
    return tuple(sorted(segments, reverse=True)), max(size), sum(d >= 3 for d in degree)


def transmission(adj, source):
    distance = [-1] * len(adj)
    distance[source] = 0
    queue = [source]
    for v in queue:
        for u in adj[v]:
            if distance[u] == -1:
                distance[u] = distance[v] + 1
                queue.append(u)
    if len(queue) != len(adj):
        raise ValueError("disconnected verification graph")
    return sum(distance)


def walk_segments(adj):
    lengths = []
    for start, neighbors in enumerate(adj):
        if len(neighbors) == 2:
            continue
        for first in neighbors:
            prev, v, length = start, first, 1
            while len(adj[v]) == 2:
                x, y = adj[v]
                prev, v = v, y if prev == x else x
                length += 1
            if start < v:
                lengths.append(length)
    return tuple(sorted(lengths, reverse=True))


def assignments(counts, same_leaf_group, prefix):
    check_time(VERIFY_END)
    k = len(prefix)
    if k == len(same_leaf_group):
        yield prefix
        return
    # Pendant segments at the same vertex can be permuted without changing T.
    lo = prefix[-1] if same_leaf_group[k] else 0
    for i in range(lo, len(counts)):
        if counts[i]:
            counts[i] -= 1
            prefix.append(i)
            yield from assignments(counts, same_leaf_group, prefix)
            prefix.pop()
            counts[i] += 1


def subdivisions(D):
    # Suppressing degree-two vertices gives a degree-two-free skeleton with
    # len(D) edges. Conversely, assigning D to its edges gives every realization.
    s, n = len(D), 1 + sum(D)
    values = sorted(set(D))
    counts = [D.count(x) for x in values]
    for gaps in TreeCatalog(VERIFY_END, skeletons_only=True).trees(s + 1):
        edges = [(v - gap, v) for v, gap in enumerate(gaps, 1)]
        degree = [0] * (s + 1)
        for u, v in edges:
            degree[u] += 1
            degree[v] += 1
        slots = sorted((v if degree[u] == 1 else u if degree[v] == 1 else -1, u, v)
                       for u, v in edges)
        same = [i > 0 and tag >= 0 and slots[i - 1][0] == tag
                for i, (tag, _, _) in enumerate(slots)]
        for choice in assignments(counts, same, []):
            adj = [[] for _ in range(n)]
            fresh = s + 1
            for (_, u, v), index in zip(slots, choice):
                for _ in range(values[index] - 1):
                    adj[u].append(fresh)
                    adj[fresh].append(u)
                    u = fresh
                    fresh += 1
                adj[u].append(v)
                adj[v].append(u)
            yield adj


def verify(n, edges, D, minimum):
    check_time(VERIFY_END)
    if len(edges) != n - 1 or sum(D) != n - 1:
        raise ValueError("incorrect witness order or edge count")
    adj = [[] for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v or v in adj[u]:
            raise ValueError("invalid witness edge")
        adj[u].append(v)
        adj[v].append(u)

    # BFS also checks connectivity; together with the edge count this proves treeness.
    actual = max(transmission(adj, v) for v in range(n))
    branches = [v for v in range(n) if len(adj[v]) >= 3]
    if actual != minimum or walk_segments(adj) != D or len(branches) < 3:
        raise ValueError("direct witness checks disagree with the search")

    # Recheck global optimality by generating from D rather than filtering by n.
    # A single BFS sum >= minimum rules out a strictly better competitor.
    seen = False
    for other in subdivisions(D):
        seen = True
        vertices = sorted(range(n), key=lambda v: len(other[v]) != 1)
        if not any(transmission(other, v) >= minimum for v in vertices):
            raise ValueError("direct verification found a smaller group member")
    if not seen:
        raise ValueError("verification generated no realizations")
    return {"n": n, "D": D, "minimum_M": minimum, "edges": edges,
            "branch_vertices": branches}


def main():
    last, total, partial, n = 1, 0, 0, 2
    verifying = False

    def result(status, note, witness=None):
        checked = (f"All {total} non-isomorphic trees on 2 through {last} vertices, "
                   "with all segment sequences and ties included"
                   if last >= 2 else "No complete vertex orders")
        if partial:
            checked += (f"; additionally the first {partial} trees on {n} vertices "
                        "in catalog order, without deciding minima for that order")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        catalog = TreeCatalog(SEARCH_END)
        # No numerical upper bound was reported for the paper's special family.
        # Search all shapes of D, in increasing order, including beyond order 18.
        while n <= 24:
            minima = {}
            for gaps in catalog.trees(n):
                D, m, branches = score(gaps)
                entry = minima.get(D)
                if entry is None or m < entry[0]:
                    minima[D] = (m, [(gaps, branches)])
                elif m == entry[0]:
                    entry[1].append((gaps, branches))
                partial += 1

            last, total, partial = n, total + partial, 0
            for D, (m, winners) in minima.items():
                for gaps, branches in winners:
                    if branches >= 3:
                        verifying = True
                        edges = [(v - gap, v) for v, gap in enumerate(gaps, 1)]
                        witness = verify(n, edges, D, m)
                        return result("counterexample",
                                      "Direct distance sums and exhaustive skeleton subdivisions confirm the minimum.",
                                      witness)
            n += 1
        return result("none_found",
                      "No minimizer in the completed range had at least three branch vertices.")
    except Cutoff:
        if verifying:
            return result("error", "A candidate remained unverified at the verification cutoff.")
        return result("none_found",
                      "The search cutoff was reached without a three-or-more-branch minimizer in any completed order.")
    except Exception as exc:
        return result("error", f"The computation failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
