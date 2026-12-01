```python
import time

START = time.monotonic()
DEADLINE = START + 865  # Reserve time for independent verification and JSON output.

import itertools
import json
import math
from collections import deque


class Cutoff(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Cutoff


def bits(x):
    while x:
        tick()
        b = x & -x
        yield b
        x ^= b


def mask(indices):
    return sum(1 << i for i in indices)


def labels(x):
    return [b.bit_length() - 1 for b in bits(x)]


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Index:
    """Bit positions in a family index facets; bit positions in a facet index vertices."""

    def __init__(self, n, d, facets):
        self.n, self.d = n, d
        self.facets = sorted(facets)
        self.pos = {}
        self.star = {}
        for i, f in enumerate(self.facets):
            tick()
            h = 1 << i
            self.pos[f] = h
            s = f
            while True:
                tick()
                self.star[s] = self.star.get(s, 0) | h
                if not s:
                    break
                s = (s - 1) & f
        self.all = (1 << len(self.facets)) - 1
        self.adj = []
        for f in self.facets:
            tick()
            nb = 0
            for v in bits(f):
                nb |= self.star[f ^ v]
            self.adj.append(nb ^ self.pos[f])
        # Stars of ridges and facets are complete graphs. Include the empty star
        # key (the star of the empty face), which tests global connectivity.
        self.star_tests = [h for s, h in self.star.items() if pop(s) <= d - 2]

    def neighbors(self, family):
        out = 0
        for h in bits(family):
            out |= self.adj[h.bit_length() - 1]
        return out

    def layers(self, family, source):
        seen = front = source
        while front:
            tick()
            yield front
            front = self.neighbors(front) & family & ~seen
            seen |= front

    def witness(self, family, a, b, distance):
        def unpack(h):
            return labels(self.facets[h.bit_length() - 1])

        return dict(n=self.n, d=self.d, facets=[unpack(h) for h in bits(family)],
                    endpoints=[unpack(a), unpack(b)], distance=distance)


def smaller(x, y):
    return y if x is None or pop(y) < pop(x) else x


def normal_cut(idx, family, free, best=None):
    """A disconnected star must acquire a new neighbor of each separated side."""
    for inc in idx.star_tests:
        tick()
        here = inc & family
        if not (here & (here - 1)):
            continue
        side = 0
        for front in idx.layers(here, here & -here):
            side |= front
        if side != here:
            available = inc & free
            for separated in (side, here ^ side):
                best = smaller(best, available & idx.neighbors(separated))
                if not best:
                    return 0
    return best


def hole(idx, family, base):
    """Find a maximal nonface clique globally (base=0) or in a vertex link."""
    edges = [0] * idx.n
    vertices = 0
    for h in bits(family & idx.star.get(base, 0)):
        f = idx.facets[h.bit_length() - 1] ^ base
        vertices |= f
        for v in bits(f):
            edges[v.bit_length() - 1] |= f ^ v

    def bk(r, p, x):
        tick()
        if family & idx.star.get(base | r | p, 0):
            return None  # Even the union of all possible extensions is a face.
        if not (p | x):
            return r
        pivot = (p | x) & -(p | x)
        choices = p & ~edges[pivot.bit_length() - 1]
        for v in bits(choices):
            nb = edges[v.bit_length() - 1]
            found = bk(r | v, p & nb, x & nb)
            if found is not None:
                return found
            p ^= v
            x |= v
        return None

    return bk(0, vertices, 0)


def link_requirement(idx, family):
    for i in range(idx.n):
        tick()
        v = 1 << i
        clique = hole(idx, family, v)
        if clique is not None:
            # Adding facets cannot remove clique edges. A completion with a
            # flag link must therefore cover the whole clique in that link.
            return v | clique
    return None


def cyclic_cases(progress):
    # Cheap symmetry-restricted search, including orders beyond both examples.
    # An orbit seed contains 0 and lies in [0,d+1]; translation is modulo n.
    jobs = []
    for d in range(3, 6):
        for n in range(d + 2, 25):
            tick()
            ground = (1 << n) - 1
            by_rep = {}
            for rest in itertools.combinations(range(1, d + 2), d - 1):
                tick()
                f = 1 | mask(rest)
                orbit = []
                first = f
                while True:
                    tick()
                    orbit.append(f)
                    f = ((f << 1) & ground) | (f >> (n - 1))
                    if f == first:
                        break
                by_rep[min(orbit)] = orbit
            universe = set()
            for orbit in by_rep.values():
                tick()
                universe.update(orbit)
            idx = Index(n, d, universe)
            orbits = []
            for rep, orbit in sorted(by_rep.items()):
                tick()
                orbits.append((idx.pos[rep], sum(idx.pos[f] for f in orbit)))
            for r in range(1, min(3, len(orbits)) + 1):
                cost = math.comb(len(orbits), r) * n * r * r * d
                jobs.append((cost, n, d, r, idx, orbits))

    for _, n, d, r, idx, orbits in sorted(jobs, key=lambda j: j[:4]):
        tick()
        key = (n, d, r)
        for group in itertools.combinations(orbits, r):
            tick()
            family = sum(h for _, h in group)  # Distinct translation orbits are disjoint.
            found = None
            for root, _ in group:
                tick()
                seen = 0
                for distance, front in enumerate(idx.layers(family, root)):
                    seen |= front
                if seen != family:
                    break
                # Eccentricity is constant on an orbit. Nonempty orbits cover
                # every vertex, but not necessarily every face star connectedly.
                if distance > n - d:
                    if (normal_cut(idx, family, 0) is None
                            and hole(idx, family, 0) is not None
                            and link_requirement(idx, family) is None):
                        found = idx.witness(family, root, front & -front, distance)
                    break  # Domain tests do not depend on the chosen endpoints.
            progress[key] = progress.get(key, 0) + 1
            if found is not None:
                return found
    return None


def distance_filter(idx, family, free, a, b):
    """Reject existing short paths and forbid single facets creating one."""
    c = idx.n - idx.d
    cumulative = []
    boundary = 0
    distance = -1
    for k, front in enumerate(idx.layers(family, a)):
        if front & b:
            if k <= c:
                return None, 0
            distance = k
            break
        if k <= c - 2:
            boundary |= idx.neighbors(front)
            cumulative.append(boundary)
    for k, front in enumerate(idx.layers(family, b)):
        if k > c - 2:
            break
        # Walk a -> ... -> new facet -> ... -> b, length at most c.
        left = cumulative[min(c - 2 - k, len(cumulative) - 1)]
        free &= ~(left & idx.neighbors(front))
    return distance, free


def unrestricted(n, d):
    # Up to C(12,5)=792 facet variables. No table of facet families, paths,
    # permutations, or search history is kept; siblings share a DFS prefix.
    def all_facets():
        for t in itertools.combinations(range(n), d):
            tick()
            yield mask(t)

    idx = Index(n, d, all_facets())
    ground = (1 << n) - 1
    A = (1 << d) - 1
    a = idx.pos[A]

    def dfs(family, free, b, required):
        tick()
        distance, free = distance_filter(idx, family, free, a, b)
        if distance is None:
            yield None
            return
        best = None
        for inc in required:
            tick()
            if not (family & inc):
                best = smaller(best, free & inc)
                if not best:
                    yield None
                    return
        best = normal_cut(idx, family, free, best)
        if best is None:
            need = link_requirement(idx, family)
            if need is not None:
                best = free & idx.star.get(need, 0)
            else:
                if distance <= n - d or hole(idx, family, 0) is None:
                    raise RuntimeError("inconsistent completed DFS node")
                yield idx.witness(family, a, b, distance)
                return
        yield None  # One classified preorder node, including a cut with no options.
        for h in bits(best):
            # Partition completions by their first chosen member of this
            # necessary cut. Earlier siblings' choices are excluded thereafter.
            free ^= h
            yield from dfs(family | h, free, b, required)

    # Strict reading: nonflag globally AND flag at every vertex, not merely
    # "at most one". A smallest nonface clique must be a triangle: if its
    # size were >=4, deleting a vertex would give a nonface clique in its link.
    for s in range(max(0, 2 * d - n), d - 1):
        tick()
        B = ((1 << s) - 1) | (((1 << (d - s)) - 1) << d)
        b = idx.pos[B]
        cells = (A & B, A & ~B, B & ~A, ground & ~(A | B))
        for t in itertools.combinations(range(n), 3):
            tick()
            T = mask(t)
            if not (T & ~A) or not (T & ~B):
                continue
            # Relabel within the four cells preserving both endpoints: the
            # triangle vertices can be the lowest-numbered ones in each cell.
            if any((cell & ~T) and (cell & T) >= ((cell & ~T) & -(cell & ~T))
                   for cell in cells):
                continue
            required = [idx.star[v] for v in bits(ground)]
            required.extend(idx.star[T ^ v] for v in bits(T))
            family = a | b
            free = idx.all & ~(family | idx.star.get(T, 0))
            yield from dfs(family, free, b, required)


def verify(w):
    # Independent implementation: ordinary sets, pairwise intersections,
    # induced-graph BFS, and clique tests by subsets rather than Bron-Kerbosch.
    n, d = w["n"], w["d"]
    vertices = frozenset(range(n))
    facets = []
    faces = set()
    for row in w["facets"]:
        tick()
        f = frozenset(row)
        if len(f) != d or len(row) != d or not f <= vertices:
            return False
        facets.append(f)
        for k in range(d + 1):
            for t in itertools.combinations(row, k):
                tick()
                faces.add(frozenset(t))
    if (not facets or len(set(facets)) != len(facets)
            or any(frozenset([v]) not in faces for v in vertices)):
        return False

    adj = [set() for _ in facets]
    for i, j in itertools.combinations(range(len(facets)), 2):
        tick()
        if len(facets[i] & facets[j]) == d - 1:
            adj[i].add(j)
            adj[j].add(i)

    def bfs(start, allowed):
        dist = {start: 0}
        queue = deque([start])
        while queue:
            tick()
            i = queue.popleft()
            for j in adj[i]:
                tick()
                if j in allowed and j not in dist:
                    dist[j] = dist[i] + 1
                    queue.append(j)
        return dist

    for face in faces:  # Includes the empty face, ridges, and facets.
        tick()
        star = set()
        for i, f in enumerate(facets):
            tick()
            if face <= f:
                star.add(i)
        if len(bfs(next(iter(star)), star)) != len(star):
            return False

    def flag(face_set, largest):
        vs = sorted(v for v in vertices if frozenset([v]) in face_set)
        # Any larger clique contains a nonface clique of size largest+1.
        for k in range(3, min(len(vs), largest + 1) + 1):
            for t in itertools.combinations(vs, k):
                tick()
                if (frozenset(t) not in face_set
                        and all(frozenset(p) in face_set for p in itertools.combinations(t, 2))):
                    return False
        return True

    if flag(faces, d):
        return False
    for v in vertices:
        tick()
        link = set()
        for f in faces:
            tick()
            if v in f:
                link.add(f.difference([v]))
        if not flag(link, d - 1):
            return False
    left, right = (frozenset(e) for e in w["endpoints"])
    if left not in facets or right not in facets:
        return False
    distance = bfs(facets.index(left), set(range(len(facets)))).get(facets.index(right))
    return distance == w["distance"] and distance > n - d


def main():
    global DEADLINE
    orbit_counts, node_counts, exhausted = {}, {}, set()
    orbits_done = False
    witness = None
    status = "none_found"
    note = "The scheduled ranges were exhausted without a counterexample."
    try:
        candidate = cyclic_cases(orbit_counts)
        if candidate is None:
            orbits_done = True
            cases = sorted(((n, d) for d in range(3, 6) for n in range(d + 2, 13)),
                           key=lambda nd: (math.comb(*nd), nd))
            streams = {key: unrestricted(*key) for key in cases}
            # Cheapest universes first, in increasing work quanta so a hard
            # small order cannot consume the whole budget before larger orders.
            quota = 32
            while streams and candidate is None:
                tick()
                for key in cases:
                    tick()
                    if key not in streams:
                        continue
                    for _ in range(quota):
                        tick()
                        try:
                            result = next(streams[key])
                        except StopIteration:
                            exhausted.add(key)
                            del streams[key]
                            break
                        node_counts[key] = node_counts.get(key, 0) + 1
                        if result is not None:
                            candidate = result
                            break
                    if candidate is not None:
                        break
                quota *= 2
        if candidate is not None:
            DEADLINE = START + 890
            if not verify(candidate):
                raise RuntimeError("independent verification rejected the candidate")
            witness = candidate
            status = "counterexample"
            note = "Independent face-set verification confirmed the hypotheses and endpoint distance."
    except Cutoff:
        note = "The wall-clock cutoff was reached without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"The search failed ({type(exc).__name__}: {exc})."

    checked = ("Cyclic window search: d=3..5, n=d+2..24, unions of 1..3 distinct "
               "translation orbits generated by d-sets containing 0 in [0,d+1]")
    if orbits_done:
        checked += ", exhaustive within this class."
    else:
        checked += ("; (n,d,orbit_count)=completed prefix length in lexicographic "
                    "order of orbit minima as integer facet masks, unlisted zero: "
                    + ", ".join(f"{k}={v}" for k, v in sorted(orbit_counts.items())) + ".")
    checked += (" Unrestricted search: d=3..5, n=d+2..12; (n,d)=classified DFS "
                "preorder prefix length in the script's endpoint/triangle representative "
                "order, * means exhaustive up to relabeling, unlisted zero: "
                + ", ".join(f"{k}={v}{'*' if k in exhausted else ''}"
                            for k, v in sorted(node_counts.items())) + ".")
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
