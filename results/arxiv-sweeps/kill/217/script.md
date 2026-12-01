```python
import time

START = time.monotonic()
DEADLINE = START + 840
VERIFY_DEADLINE = START + 887

import json
from functools import lru_cache
from itertools import combinations

MAX_N = 14
BATCH_CAP = 32768


class TimeLimit(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


# Strict reading: nonisomorphism is rooted; different root orbits on the
# same graph qualify. A minor need not be induced. Unequal orders are
# distinguished by cardinality. No computational range was reported.
#
# Generate rooted types directly. At a root there is an unordered multiset
# of incident blocks, each decorated at its other vertices by rooted types.
# By the stated block characterization the possible blocks are edges,
# 2-connected outerplanar blocks, and K4. Conversely these gluings are safe:
# a 2-connected minor must be a minor of a single block.
#
# A 2-connected outerplanar block has a unique Hamiltonian boundary cycle:
# using a chord in such a cycle would strand vertices on one side of it.
# Thus it is a polygon with noncrossing chords. Fixing vertex 0 leaves
# only reflection to quotient out. For K4 all three children are unordered.

@lru_cache(maxsize=MAX_N)
def chord_data(k):
    chords = tuple(
        (i, j) for i in range(k) for j in range(i + 2, k)
        if (i, j) != (0, k - 1)
    )
    index = {e: i for i, e in enumerate(chords)}
    conflicts = []
    reflected = []
    for a, b in chords:
        poll()
        conflicts.append(sum(
            1 << i for i, (x, y) in enumerate(chords)
            if a < x < b < y or x < a < y < b
        ))
        reflected.append(1 << index[tuple(sorted(((-a) % k, (-b) % k)))])
    return chords, conflicts, reflected


def polygons(k):
    chords, conflicts, reflected = chord_data(k)

    def visit(available, mask, mirror):
        poll()
        yield mask, mirror
        while available:
            poll()
            bit = available & -available
            available ^= bit
            i = bit.bit_length() - 1
            yield from visit(available & ~conflicts[i], mask | bit,
                             mirror | reflected[i])

    yield from visit((1 << len(chords)) - 1, 0, 0)


def has_four(tree):
    return any(mask == -1 or any(map(has_four, kids))
               for _, mask, kids in tree)


def children(total, count, need_four):
    """Stream ordered child trees of the prescribed total vertex count."""
    poll()
    if total < count or (need_four and total - count < 3):
        return
    if total == count:
        yield ((),) * count
    elif count == 1:
        for t in forest(total - 1, need_four):
            poll()
            yield (t,)
    else:
        for size in range(1, total - count + 2):
            left = total - size
            must = need_four and left - (count - 1) < 3
            for t in forest(size - 1, must):
                poll()
                for tail in children(left, count - 1, need_four and not has_four(t)):
                    poll()
                    yield (t,) + tail


def branches(weight, need_four):
    """A branch has 'weight' vertices besides its attachment root."""
    for k in range(2, weight + 2):
        poll()
        if k == 4:
            for kids in children(weight, 3, False):
                poll()
                if kids[0] <= kids[1] <= kids[2]:
                    yield (4, -1, kids)
        for kids in children(weight, k - 1, need_four):
            poll()
            for mask, mirror in polygons(k):
                poll()
                if mask < mirror or (mask == mirror and kids <= kids[::-1]):
                    yield (k, mask, kids)


def forest(weight, need_four=False, least=1, floor=()):
    """Canonical rooted code: branches sorted by (weight, branch code)."""
    poll()
    if need_four and weight < 3:
        return
    if weight == 0:
        yield ()
        return
    for w in range(least, weight + 1):
        rest = weight - w
        if 0 < rest < w:
            continue
        for b in branches(w, need_four and rest < 3):
            poll()
            if w == least and b < floor:
                continue
            still_need = need_four and b[1] != -1 and not any(map(has_four, b[2]))
            for tail in forest(rest, still_need, w, b):
                poll()
                yield (b,) + tail


def graph(tree):
    adj = [0]

    def edge(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    def attach(root, t):
        for k, mask, kids in t:
            poll()
            v = [root] + list(range(len(adj), len(adj) + k - 1))
            adj.extend([0] * (k - 1))
            if mask == -1:
                for a, b in combinations(v, 2):
                    edge(a, b)
            else:
                for j in range(1, k):
                    edge(v[j - 1], v[j])
                if k > 2:
                    edge(v[-1], v[0])
                chords = chord_data(k)[0]
                while mask:
                    bit = mask & -mask
                    mask ^= bit
                    a, b = chords[bit.bit_length() - 1]
                    edge(v[a], v[b])
            for a, child in zip(v[1:], kids):
                attach(a, child)

    attach(0, tree)
    return adj


def coarse(adj):
    # Both invariants are determined after the first refinement.
    return adj[0].bit_count(), bytes(sorted(a.bit_count() for a in adj))


def quotient(adj):
    # Refine cells in canonical order; root singleton stays last. Local
    # integer color names alone would NOT be a cross-graph signature.
    cells = [(1 << len(adj)) - 2, 1]
    while True:
        poll()
        nxt = []
        for c in cells:
            if c & (c - 1) == 0:
                nxt.append(c)
                continue
            groups = {}
            todo = c
            while todo:
                bit = todo & -todo
                todo ^= bit
                row = adj[bit.bit_length() - 1]
                sig = bytes((row & d).bit_count() for d in cells)
                groups[sig] = groups.get(sig, 0) | bit
            nxt.extend(groups[s] for s in sorted(groups))
        if len(nxt) == len(cells):
            break
        cells = nxt

    # Equal joint-WL histograms imply identical ordered splits each round.
    # Conversely equal sized, root-marked equitable quotients give equal
    # histograms by induction. Store the whole quotient, not its hash.
    key = bytearray([len(cells)])
    sizes = [c.bit_count() for c in cells]
    variable = False
    for i, c in enumerate(cells):
        row = adj[(c & -c).bit_length() - 1]
        key.append(sizes[i])
        for j, d in enumerate(cells):
            degree = (row & d).bit_count()
            key.append(degree)
            if 0 < degree < sizes[j] - int(i == j):
                variable = True
    # If all relations are full or empty, every cell-respecting bijection
    # is an isomorphism, so this source needs no partner scan.
    return bytes(key) if variable else None


def explicit(adj):
    return {
        "n": len(adj), "root": 0,
        "edges": [[i, j] for i, j in combinations(range(len(adj)), 2)
                  if adj[i] & (1 << j)]
    }


# Independent verification below works on the explicit witness only. It
# uses neither the block characterization nor canonical codes or quotients.
def unpack(obj):
    n, root = obj["n"], obj["root"]
    if type(n) is not int or n < 1 or type(root) is not int or not 0 <= root < n:
        raise ValueError("invalid graph order or root")
    a = [set() for _ in range(n)]
    for x, y in obj["edges"]:
        poll()
        if (type(x) is not int or type(y) is not int or
                not 0 <= x < n or not 0 <= y < n or x == y or y in a[x]):
            raise ValueError("invalid simple edge list")
        a[x].add(y)
        a[y].add(x)
    seen = {root}
    todo = [root]
    while todo:
        poll()
        fresh = a[todo.pop()] - seen
        seen.update(fresh)
        todo.extend(fresh)
    if len(seen) != n:
        raise ValueError("disconnected witness graph")
    return a, root


def minor_by_contractions(a):
    # In a connected graph any five branch sets of a model can be grown
    # to cover the graph, absorbing one adjacent unused vertex at a time.
    # Their five spanning trees then use exactly n-5 contraction edges.
    n = len(a)
    if n < 5:
        return False
    edges = [(i, j) for i in range(n) for j in a[i] if i < j]
    for chosen in combinations(edges, n - 5):
        poll()
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        for x, y in chosen:
            u, v = find(x), find(y)
            if u == v:
                break
            parent[u] = v
        else:
            image = [find(i) for i in range(n)]
            q = {v: set() for v in image}
            for x, y in edges:
                u, v = image[x], image[y]
                if u != v:
                    q[u].add(v)
                    q[v].add(u)
            # Extra edges can be deleted, including an edge between poles.
            if any(len(q[u] & q[v]) >= 3 for u, v in combinations(q, 2)):
                return True
    return False


def joint_refinement(a, r, b, s):
    n = len(a)
    neighbors = list(a) + [{n + y for y in row} for row in b]
    color = [int(i == r or i == n + s) for i in range(len(neighbors))]
    while True:
        poll()
        names = {}
        new = []
        for i, ns in enumerate(neighbors):
            sig = (color[i], tuple(sorted(color[j] for j in ns)))
            new.append(names.setdefault(sig, len(names)))
        if len(names) == len(set(color)):
            return sorted(new[:n]) == sorted(new[n:])
        color = new


def rooted_iso(a, r, b, s):
    if len(a) != len(b) or len(a[r]) != len(b[s]):
        return False
    choices = {u: [v for v in range(len(b)) if v != s and len(b[v]) == len(a[u])]
               for u in range(len(a)) if u != r}
    order = sorted(choices, key=lambda u: (len(choices[u]), -len(a[u])))
    image = {r: s}
    used = {s}

    def extend(i):
        poll()
        if i == len(order):
            return True
        u = order[i]
        for v in choices[u]:
            poll()
            if v in used or any((x in a[u]) != (y in b[v]) for x, y in image.items()):
                continue
            image[u] = v
            used.add(v)
            if extend(i + 1):
                return True
            used.remove(v)
            del image[u]
        return False

    return extend(0)


def verify(w):
    a, r = unpack(w["G"])
    b, s = unpack(w["H"])
    if len(a) != len(b) or not joint_refinement(a, r, b, s):
        raise ValueError("joint refinement distinguishes the candidate")
    if rooted_iso(a, r, b, s):
        raise ValueError("candidate graphs are rooted isomorphic")
    if minor_by_contractions(a) or minor_by_contractions(b):
        raise ValueError("candidate contains a forbidden minor")


progress = dict(full=3, n=None, prior=0, batch=0, partners=0, verifying=False)


def checked():
    full = progress["full"]
    text = (f"All same-order pairs for 4 <= n <= {full}"
            if full >= 4 else "No complete order n >= 4")
    text += " (outerplanar/outerplanar pairs discharged by Theorem 1.1)"
    if progress["n"] is not None:
        text += (
            f"; n={progress['n']}, in generator order: first {progress['prior']} "
            f"K4-containing rooted types fully covered, next {progress['batch']} "
            f"quotients classified, first {progress['partners']} rooted partner "
            "types fully processed against this batch"
        )
    return text


def search():
    global DEADLINE
    end = object()
    for n in range(4, MAX_N + 1):
        poll()
        progress.update(n=n, prior=0, batch=0, partners=0)
        sources = forest(n - 1, True)
        exhausted = False
        while not exhausted:
            poll()
            table = {}
            stored = 0
            while stored < BATCH_CAP:
                poll()
                t = next(sources, end)
                if t is end:
                    exhausted = True
                    break
                a = graph(t)
                key = quotient(a)
                if key is not None:
                    table.setdefault(coarse(a), {}).setdefault(key, []).append(t)
                    stored += 1
                progress["batch"] += 1

            # Stream ALL rooted partners, including outerplanar ones.
            # Replaying for each bounded batch avoids eviction-induced gaps.
            if table:
                for t in forest(n - 1):
                    poll()
                    a = graph(t)
                    bucket = table.get(coarse(a))
                    if bucket is not None:
                        for other in bucket.get(quotient(a), ()):
                            poll()
                            if other != t:
                                progress["verifying"] = True
                                DEADLINE = VERIFY_DEADLINE
                                w = {"G": explicit(graph(other)), "H": explicit(a)}
                                verify(w)
                                return w
                    progress["partners"] += 1
            progress["prior"] += progress["batch"]
            progress.update(batch=0, partners=0)
        progress.update(full=n, n=None)
    return None


def main():
    status, witness = "none_found", None
    try:
        witness = search()
        if witness is None:
            note = "The configured order range was exhausted without a counterexample."
        else:
            status = "counterexample"
            note = "The explicit pair passed independent definition-level verification."
    except TimeLimit:
        if progress["verifying"]:
            status = "error"
            note = "The independent verification deadline expired before a witness was certified."
        else:
            note = "The search reached its wall-time cutoff without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"The computation stopped with {type(exc).__name__}: {exc}."
    coverage = checked() + ("; also the reported pair" if witness is not None else "")
    print(json.dumps(dict(status=status, checked=coverage, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
