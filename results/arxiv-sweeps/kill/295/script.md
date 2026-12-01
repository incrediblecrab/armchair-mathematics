```python
import time

START = time.monotonic()

import sys
sys.dont_write_bytecode = True

import json
from functools import lru_cache

MAX_N = 14
SEARCH_END = START + 875
VERIFY_END = START + 887
deadline = SEARCH_END
BIT = tuple(1 << i for i in range(MAX_N))
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Faces are unoriented cyclic walks. In this domain their four vertices are
# distinct: a repeated vertex in a simple length-four facial walk forces a
# doubled two-edge path, whose corners exhaust the vertex links of an isolated
# tree (or one edge used four times, impossible in a closed surface).
#
# Why inverse splits from K4 suffice:
# Walk parity induces a nonzero map H_1(RP2; F_2) -> F_2, since faces are even
# and the graph is non-bipartite. Thus every simple 4-cycle bounds a disk.
# If some 4-cycle is nonfacial, take an inclusion-minimal nonfacial 4-disk.
# It has an interior vertex of degree <= 3: the disk curvature sum is
# sum_int(4-deg) + sum_boundary(3-deg) = 4, and some boundary degree is >= 3.
# The disk is bipartite. For an interior vertex and a cofacial opposite,
# adjacency is impossible and any common-neighbour obstruction lies in the
# disk: an obstructing edge with both ends on the boundary would join opposite
# bipartition classes there, hence would already be a boundary edge.
# Without a nonfacial 4-cycle, take a degree <= 3 vertex by Euler's formula.
# Degree two always gives a contraction. At degree three, a third common
# neighbour would give three 4-cycles on a K_{2,3}, all facial by minimality
# (or absence of nonfacial 4-cycles). Their corners exhaust a sphere component.
# The only remaining way all three diagonals at the vertex can fail is that
# each opposite is the third neighbour; the three faces then exhaust K4.
# Contraction preserves the surface and maps an odd walk to an odd walk.
# Conversely, splitting is local to a disk and an odd walk lifts using
# even-length detours between the split copies as necessary.


class Map:
    __slots__ = ("n", "faces", "adj", "deg", "_sides")

    def __init__(self, n, faces):
        self.n = n
        self.faces = faces
        adj = [0] * n
        for a, b, c, d in faces:
            tick()
            ac, bd = BIT[a] | BIT[c], BIT[b] | BIT[d]
            adj[a] |= bd
            adj[c] |= bd
            adj[b] |= ac
            adj[d] |= ac
        self.adj = adj
        self.deg = tuple(popcount(x) for x in adj)
        self._sides = None

    def diagonals(self):
        adj = self.adj
        for i, (a, b, c, d) in enumerate(self.faces):
            tick()
            if not (adj[a] & BIT[c]) and (adj[a] & adj[c]) == (BIT[b] | BIT[d]):
                yield i, 0
            if not (adj[b] & BIT[d]) and (adj[b] & adj[d]) == (BIT[a] | BIT[c]):
                yield i, 1

    def sides(self):
        # Each directed edge indexes the two incident faces, both written
        # starting with that directed edge. No global orientation is assumed.
        if self._sides is None:
            table = {}
            for i, f in enumerate(self.faces):
                tick()
                for k, a in enumerate(f):
                    b, c, d = f[(k + 1) & 3], f[(k + 2) & 3], f[(k + 3) & 3]
                    table.setdefault((a, b), []).append((i, (a, b, c, d)))
                    table.setdefault((b, a), []).append((i, (b, a, d, c)))
            self._sides = table
        return self._sides

    def splits(self):
        table = self.sides()
        for v in range(self.n):
            tick()
            mask = self.adj[v]
            u = (mask & -mask).bit_length() - 1
            face, walk = table[v, u][0]
            start = (u, face)
            neighbours, replacements = [], []
            for _ in range(self.deg[v]):
                tick()
                neighbours.append(u)
                f = self.faces[face]
                replacements.append((face, tuple(self.n if x == v else x for x in f)))
                u = walk[3]
                left, right = table[v, u]
                face, walk = right if left[0] == face else left
            require((u, face) == start and len(set(neighbours)) == self.deg[v],
                    "Invalid cyclic vertex link during splitting")

            # The complementary interval gives the same split with copies swapped.
            for i, b in enumerate(neighbours):
                tick()
                faces = list(self.faces)
                for j in range(i + 1, len(neighbours)):
                    tick()
                    h, replacement = replacements[j - 1]
                    faces[h] = replacement
                    d = neighbours[j]
                    child = tuple(faces) + ((v, b, self.n, d),)
                    yield (v, b, d), Map(self.n + 1, child)

    def rooted_code(self, face, oriented):
        # A root flag fixes a deterministic dual BFS and first-use labelling.
        # The code contains every facial cycle, not just the abstract graph.
        table = self.sides()
        pending = [(face, oriented)]
        seen = BIT[face]
        labels = [-1] * self.n
        fresh = 0
        out = bytearray()
        pos = 0
        while pos < len(pending):
            tick()
            i, f = pending[pos]
            pos += 1
            for k, u in enumerate(f):
                if labels[u] < 0:
                    labels[u] = fresh
                    fresh += 1
                out.append(labels[u])
                left, right = table[f[(k + 1) & 3], u]
                other = right if left[0] == i else left
                bit = BIT[other[0]]
                if not (seen & bit):
                    seen |= bit
                    pending.append(other)
        require(len(pending) == len(self.faces), "Disconnected face traversal")
        return bytes(out)

    def marked_codes(self, i, k):
        f = self.faces[i]
        for t in (k, k + 2):
            tick()
            a, b, c, d = (f[(t + j) & 3] for j in range(4))
            yield self.rooted_code(i, (a, b, c, d))
            yield self.rooted_code(i, (a, d, c, b))

    def rank(self, i, k):
        f, deg = self.faces[i], self.deg
        a, c = deg[f[k]], deg[f[k + 2]]
        b, d = deg[f[k + 1]], deg[f[(k + 3) & 3]]
        return min(a, c), max(a, c), min(b, d), max(b, d)

    def canonical_child_key(self):
        # Minimise (degree rank, rooted code) over eligible marked diagonals.
        # All minimisers are one automorphism orbit, hence give one parent
        # isomorphism class. Accept only if the generating split is in it.
        mark = (len(self.faces) - 1, 0)
        rank = self.rank(*mark)
        ties = []
        for diag in self.diagonals():
            tick()
            r = self.rank(*diag)
            if r < rank:
                return None
            if r == rank and diag != mark:
                ties.append(diag)
        key = min(self.marked_codes(*mark))
        for diag in ties:
            tick()
            if any(code < key for code in self.marked_codes(*diag)):
                return None
        return key


def obstruction(m):
    # Strictly the four vertices of the chosen facial walk are protected.
    # Rotation/reflection for a given diagonal cannot affect later vertices.
    # A removable vertex may always be moved to the end of a good ordering.
    failures = []
    previous_face = -1
    for i, k in m.diagonals():
        tick()
        f = m.faces[i]
        if i != previous_face:
            previous_face = i
            fixed = BIT[f[0]] | BIT[f[1]] | BIT[f[2]] | BIT[f[3]]
            alive = (1 << m.n) - 1
            while alive != fixed:
                tick()
                rest = alive & ~fixed
                while rest:
                    tick()
                    bit = rest & -rest
                    rest ^= bit
                    if popcount(m.adj[bit.bit_length() - 1] & alive) <= 3:
                        alive ^= bit
                        break
                else:
                    break
            if alive == fixed:
                return None
        failures.append({
            "face_index": i,
            "diagonal": (f[k], f[k + 2]),
            "surviving_vertices": [v for v in range(m.n) if alive & BIT[v]],
        })
    return failures


def verify(w):
    # Rebuild solely from the printable witness. Glue disk faces by matching
    # unordered endpoint pairs; check closed-surface links with multiplicity.
    n, faces = w["n"], w["faces"]
    require(5 <= n <= MAX_N, "Witness size outside the search domain")
    vertices = set(range(n))
    edge_count = {}
    links = [{} for _ in range(n)]
    for f in faces:
        tick()
        require(len(f) == len(set(f)) == 4 and set(f) <= vertices,
                "Invalid quadrilateral in witness")
        for j, v in enumerate(f):
            p, q = f[j - 1], f[(j + 1) % 4]
            e = tuple(sorted((v, q)))
            edge_count[e] = edge_count.get(e, 0) + 1
            links[v].setdefault(p, []).append(q)
            links[v].setdefault(q, []).append(p)

    graph = [set() for _ in range(n)]
    for (u, v), count in edge_count.items():
        tick()
        require(u != v and count == 2, "Invalid edge gluing")
        graph[u].add(v)
        graph[v].add(u)
    for v, link in enumerate(links):
        tick()
        require(link and set(link) == graph[v] and all(len(x) == 2 for x in link.values()),
                "Vertex link is not two-regular")
        todo = [next(iter(link))]
        seen = set(todo)
        while todo:
            tick()
            for x in link[todo.pop()]:
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
        require(seen == set(link), "Disconnected vertex link")

    colour = {0: 0}
    todo = [0]
    odd = False
    while todo:
        tick()
        u = todo.pop()
        for v in graph[u]:
            tick()
            if v not in colour:
                colour[v] = 1 - colour[u]
                todo.append(v)
            elif colour[v] == colour[u]:
                odd = True
    require(len(colour) == n and odd, "Witness is disconnected or bipartite")
    # The unique connected closed surface of Euler characteristic one is RP2.
    require(n - len(edge_count) + len(faces) == 1, "Wrong surface")

    @lru_cache(maxsize=256)
    def can_finish(prefix):
        # Direct forward ordering search, independent of reverse peeling.
        tick()
        remaining = vertices - prefix
        if not remaining:
            return True
        for v in remaining:
            tick()
            if len(graph[v] & prefix) > 3:
                return False  # This vertex can never be placed, even later.
        for v in remaining:
            tick()
            if can_finish(prefix | {v}):
                return True
        return False

    claims = {}
    for rec in w["contractible_choices"]:
        tick()
        key = (rec["face_index"], frozenset(rec["diagonal"]))
        require(key not in claims, "Duplicate surviving-set claim")
        claims[key] = set(rec["surviving_vertices"])

    for i, f in enumerate(faces):
        tick()
        for a, b, c, d in (f, f[1:] + f[:1]):
            tick()
            if c in graph[a] or graph[a].intersection(graph[c]) != {b, d}:
                continue
            prefix = frozenset((a, b, c, d))
            alive = claims.pop((i, frozenset((a, c))), None)
            require(alive is not None and prefix < alive <= vertices,
                    "Missing or empty obstruction")
            for v in alive - prefix:
                tick()
                require(len(graph[v] & alive) >= 4, "Invalid surviving-set certificate")
            require(not can_finish(prefix), "Independent search found a good ordering")
    require(not claims, "Obstruction claimed for an ineligible diagonal")


def main():
    counts = {}
    complete = set()
    last_path = None
    verifying = False
    witness = None
    status = "none_found"
    note = "Every checked map admits a good ordering for some contractible diagonal."

    def visit(m, target, path):
        nonlocal last_path, verifying
        global deadline
        tick()
        if m.n == target:
            bad = obstruction(m)
            result = None
            if bad is not None:
                verifying = True
                deadline = VERIFY_END
                result = {"n": m.n, "faces": m.faces, "contractible_choices": bad}
                verify(result)
            counts[target] += 1
            last_path = path
            return result

        # Only sibling keys are retained: at most sum_v binom(deg(v),2)
        # per active ancestor, with depth <= MAX_N - 4. No level catalogue.
        siblings = set()
        for step, child in m.splits():
            tick()
            key = child.canonical_child_key()
            if key is not None and key not in siblings:
                siblings.add(key)
                hit = visit(child, target, path + (step,))
                if hit is not None:
                    return hit
        return None

    try:
        root = Map(4, ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)))
        for target in range(5, MAX_N + 1):
            tick()
            counts[target] = 0
            last_path = None
            witness = visit(root, target, ())
            if witness is not None:
                status = "counterexample"
                note = "Independent surface and forward-order checks confirm the counterexample."
                break
            complete.add(target)
    except TimeUp:
        if verifying:
            status = "error"
            note = "Verification timed out and the unverified candidate is excluded."
        else:
            note = "The search reached its time cutoff without finding a counterexample."
    except Exception as exc:
        status = "error"
        witness = None
        note = "Search failed with {}: {}.".format(type(exc).__name__, exc)

    rows = []
    for n in sorted(counts):  # At most ten summary entries.
        if n in complete:
            rows.append("n={}: all {}".format(n, counts[n]))
        else:
            rows.append("n={}: first {}, last split path {}".format(
                n, counts[n], json.dumps(last_path, separators=(",", ":"))))
    checked = ("Distinct embedded maps in increasing size and this script's canonical "
               "K4-split DFS order; path triples are (split vertex, first neighbour, "
               "second neighbour); unlisted sizes not checked: " + ("; ".join(rows) or "empty"))
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note},
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
