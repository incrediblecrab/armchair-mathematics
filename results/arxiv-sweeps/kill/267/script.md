```python
import time

DEADLINE = time.monotonic() + 840

import json


class Deadline(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def live(iterable):
    for item in iterable:
        poll()
        yield item


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compositions(total, parts):
    """Stream weak compositions in lexicographic order."""
    poll()
    if parts == 1:
        yield (total,)
        return
    for first in live(range(total + 1)):
        for tail in compositions(total - first, parts - 1):
            yield (first,) + tail


def profiles(m):
    # p[j][i] is the index of the parent of vertex (j,i) on level j-1.
    # Level 0 has one vertex. Indices run from left to right.
    if m == 1:
        yield [[], [0]]
        return

    # Diameter-rooted caterpillars. The continuing spine child is rightmost;
    # all other children are leaves. Keep both inequivalent root orientations.
    for diameter in live(range(m, 1, -1)):
        for extra in compositions(m - diameter, diameter - 1):
            p = [[], [0]]
            for leaves in live(extra):
                p.append([len(p[-1]) - 1] * (1 + leaves))
            yield p

    # Once-subdivided stars rooted at a tip. The remaining arms are identical,
    # so their left-to-right permutations give the same labeled edge set.
    # Through six edges these two families exhaust the tree shapes: branching
    # in the nonleaf core requires three arms of length at least two.
    if m >= 6 and m % 2 == 0:
        s = m // 2 - 1
        yield [[], [0], [0], [0] * s, list(range(s))]


def bk_label(p):
    # Strict reading: use the Barrientos--Krop range-relaxed level labeling
    # itself, not arbitrary injections of span at most (3m-D)/2.
    # Only the two left-layered layouts generated above are needed here.
    d = len(p) - 1
    width = [1] + [len(row) for row in p[1:]]

    # On these layouts the level excess is the number of vertices strictly
    # right of the first child's parent on the preceding level. In particular
    # it is zero on sibling-only levels, whose parent here is rightmost.
    excess = [0]
    for j in live(range(1, d + 1)):
        excess.append(width[j - 1] - 1 - p[j][0])

    # The parity of the deepest level is labeled deepest first, right to
    # left; the other parity is labeled shallowest first, left to right.
    # Between same-parity blocks skip the excess of the deeper level.
    order = list(range(d, -1, -2)) + list(range((d + 1) % 2, d + 1, 2))
    f = [None] * (d + 1)
    start = 0
    prev = None
    for j in live(order):
        if prev is not None and abs(j - prev) == 2:
            start += excess[max(j, prev)]
        row = list(range(start, start + width[j]))
        if (d - j) % 2 == 0:
            row.reverse()
        f[j] = row
        start += width[j]
        prev = j
    return f, start - 1


def completable(p, f, r):
    occupied = {a for row in live(f) for a in row}
    used = set()
    m = sum(map(len, p))
    require(len(occupied) == m + 1 and min(occupied) == 0
            and max(occupied) == r, "Invalid construction label interval")
    for j in live(range(1, len(p))):
        for i, parent in live(enumerate(p[j])):
            diff = abs(f[j][i] - f[j - 1][parent])
            require(1 <= diff <= r and diff not in used,
                    "Invalid retained edge difference")
            used.add(diff)

    # In any completing tree, contracting the connected retained tree gives
    # a rooted tree. Its remaining vertices can therefore be added parent
    # first. Conversely every successful sequence below constructs a tree.
    def extend(vertices, differences):
        poll()
        if len(vertices) == r + 1:
            return True
        for x in live(range(r + 1)):
            if x not in vertices:
                for y in live(vertices):
                    diff = abs(x - y)
                    if diff not in differences:
                        if extend(vertices | {x}, differences | {diff}):
                            return True
        return False

    return extend(occupied, used)


def retained_path(graph, a, b):
    stack = [a]
    pred = {a: None}
    while stack:
        poll()
        x = stack.pop()
        if x == b:
            path = []
            while x is not None:
                poll()
                path.append(x)
                x = pred[x]
            return path[::-1]
        for y in live(graph[x]):
            if y not in pred:
                pred[y] = x
                stack.append(y)
    return None


def verify_and_certify(p, f, r):
    # Independent provenance check. Caterpillars in this search have no
    # excess and already use the full interval, so cannot be witnesses.
    require(len(p) == 5, "Unexpected candidate outside the star family")
    s = len(p[3])
    require(s >= 2 and p == [[], [0], [0], [0] * s, list(range(s))],
            "Candidate is not the claimed diameter-rooted subdivided star")

    # This parent table is a tree: every nonroot vertex has one parent one
    # level nearer the root. The rightmost chain is a diameter (length 4),
    # and every vertex is within two of its center (2,0).
    # Independently expand the BK blocks for this shape: L4, gap of s-1,
    # L2, L0, L1, L3. No ordering choice between unequal arms is involved.
    expected = [[2 * s], [2 * s + 1], [2 * s - 1],
                list(range(2 * s + 2, 3 * s + 2)),
                list(range(s - 1, -1, -1))]
    require(f == expected and r == 3 * s + 1,
            "Candidate does not reproduce the BK construction")

    labels = [x for row in live(f) for x in row]
    require(len(set(labels)) == len(labels) and min(labels) == 0
            and max(labels) == r, "Candidate is not an interval injection")
    graph = [[] for _ in live(range(r + 1))]
    edges = []
    differences = set()
    for j in live(range(1, 5)):
        for i, a in live(enumerate(f[j])):
            b = f[j - 1][p[j][i]]
            graph[a].append(b)
            graph[b].append(a)
            edges.append([a, b])
            differences.add(abs(a - b))
    require(len(differences) == len(edges) and 0 not in differences,
            "Candidate does not have distinct positive differences")

    # Direct negative certificate, independent of the extension search:
    # exhibit an existing path closing a cycle for EVERY pair of some
    # required missing difference. No assumptions about other new edges.
    for d in live(range(r, 0, -1)):
        if d in differences:
            continue
        paths = []
        for a in live(range(r - d + 1)):
            path = retained_path(graph, a, a + d)
            if path is None or len(path) < 3:
                break
            paths.append(path)
        else:
            return {
                "interval": [0, r],
                "construction": "Barrientos-Krop range-relaxed level labeling",
                "root": [0, 0],
                "diameter_path": [[0, 0], [1, 0], [2, 0], [3, s-1], [4, s-1]],
                "parent_indices_by_level_left_to_right": p,
                "labels_by_level_left_to_right": f,
                "retained_edges_on_labels": edges,
                "missing_difference": d,
                "retained_paths_for_pairs_in_increasing_lower_endpoint": paths,
            }
    raise ValueError("Independent verification found no cycle certificate")


def main():
    done = 0
    last = "none"

    def result(status, witness, note):
        return {
            "status": status,
            "checked": (
                f"First {done} profiles for m=1..12 in increasing m: at each m "
                "all diameter-oriented caterpillar profiles by decreasing diameter "
                "then lexicographic off-spine leaf counts from the root, followed "
                "for even m>=6 by the once-subdivided (m/2)-arm star; "
                f"last finished: {last}"
            ),
            "witness": witness,
            "note": note,
        }

    try:
        for m in live(range(1, 13)):
            for p in live(profiles(m)):
                f, r = bk_label(p)
                witness = None
                if not completable(p, f, r):
                    witness = verify_and_certify(p, f, r)
                done += 1
                last = f"m={m}, parent levels={p}"
                if witness is not None:
                    d = witness["missing_difference"]
                    return result("counterexample", witness,
                                  f"Every possible edge of missing difference {d} "
                                  "closes a cycle of retained edges.")
        return result("none_found", None, "Every searched profile was completable.")
    except Deadline:
        return result("none_found", None,
                      "The time budget expired with no verified counterexample.")
    except (ValueError, IndexError, KeyError, TypeError) as exc:
        return result("error", None, f"Search or verification failed: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":"), allow_nan=False))
```
