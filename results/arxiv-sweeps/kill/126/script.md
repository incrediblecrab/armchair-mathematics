```python
import time

START = time.monotonic()
SEARCH_END = START + 860
VERIFY_END = START + 885

import json
from functools import lru_cache
from itertools import combinations


class Deadline(Exception):
    pass


def check(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def bits(mask, end=SEARCH_END):
    while mask:
        check(end)
        b = mask & -mask
        yield b
        mask ^= b


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def split(cells, facet):
    return tuple(part for c in cells for part in (c & facet, c & ~facet) if part)


class Problem:
    def __init__(self, m, r):
        self.m, self.r, self.k = m, r, m - r + 2
        self.ground = (1 << m) - 1
        self.facets = []
        self.inc = [0] * m

        # Fixed ranks <= 5: this table is polynomial in m and has at most
        # 126 entries in the search below. No table of families is built.
        for vertices in combinations(range(m), r):
            check()
            b = 1 << len(self.facets)
            self.facets.append(sum(1 << v for v in vertices))
            for v in vertices:
                self.inc[v] |= b
        self.full = (1 << len(self.facets)) - 1

    @lru_cache(maxsize=512)
    def supersets(self, s):
        result = self.full
        for v in bits(s):
            result &= self.inc[v.bit_length() - 1]
        return result

    @lru_cache(maxsize=512)
    def subsets(self, s):
        if pop(s) < self.r:
            return 0
        result = self.full
        for v in bits(self.ground ^ s):
            result &= ~self.inc[v.bit_length() - 1]
        return result

    def place(self, state, b):
        adj, used, free = state
        if not (free & b):
            return None
        f = self.facets[b.bit_length() - 1]
        adj = adj.copy()
        used |= b
        free ^= b

        # Strict flag hypothesis: forbid a SELECTED facet in an open
        # neighborhood, not an arbitrary (r+1)-clique elsewhere in the graph.
        # Only neighborhoods of vertices in f can have grown.
        for v in bits(f):
            i = v.bit_length() - 1
            n = adj[i] | (f ^ v)
            if n != adj[i]:
                adj[i] = n
                forbidden = self.subsets(n)
                if used & forbidden:
                    return None
                free &= ~forbidden
        return adj, used, free

    def orbits(self, candidates, cells):
        if len(cells) == self.m:
            yield from bits(candidates)
            return
        groups = {}
        for b in bits(candidates):
            f = self.facets[b.bit_length() - 1]
            key = tuple(pop(f & c) for c in cells)
            groups[key] = groups.get(key, 0) | b
        for group in groups.values():
            check()
            yield group

    def add_requirements(self, layers, need, t, b):
        # For chosen A,B in layers i<j, each intermediate layer must cover
        # A intersect B. This is equivalent to checking every nonempty S:
        # any S occurring at both ends is contained in that intersection.
        # Empty intersections impose only the existing nonempty-layer rule.
        f = self.facets[b.bit_length() - 1]
        new = need.copy()
        new[t] = tuple(c for c in need[t] if not (c & b))
        for j, layer in enumerate(layers):
            check()
            if abs(j - t) < 2:
                continue
            lo, hi = sorted((j, t))
            for a in bits(layer):
                s = f & self.facets[a.bit_length() - 1]
                if not s:
                    continue
                c = self.supersets(s)
                for h in range(lo + 1, hi):
                    check()
                    if not (layers[h] & c) and c not in new[h]:
                        new[h] += (c,)
        return new

    def dfs(self, layers, need, state, banned, cells):
        check()
        yield None  # One deterministic DFS node entry, also a scheduling point.
        check()
        free = state[2]
        if layers.count(0) > pop(free):
            return

        t, choices, best = -1, 0, len(self.facets) + 1
        demand = {}
        for h, requirements in enumerate(need):
            check()
            for c in requirements:
                check()
                pool = free & c
                demand[c] = demand.get(c, 0) + 1
                # Different layers need distinct facets, even for the same S.
                if demand[c] > pop(pool):
                    return
                options = pool & ~banned[h]
                size = pop(options)
                if not size:
                    return
                if size < best:
                    t, choices, best = h, options, size

        if t < 0:
            yield layers
            return

        # Branch on a necessary covering choice, not arbitrary extra facets.
        # Permutations within cells fix every placed facet and every earlier
        # orbit exclusion. Try one representative; later siblings exclude
        # that whole orbit only in layer t. Further placements refine cells.
        earlier = banned[t]
        for orbit in self.orbits(choices, cells):
            check()
            b = orbit & -orbit
            grown = self.place(state, b)
            if grown is not None:
                rows = layers.copy()
                rows[t] |= b
                exclusions = banned.copy()
                exclusions[t] = earlier
                req = self.add_requirements(layers, need, t, b)
                f = self.facets[b.bit_length() - 1]
                yield from self.dfs(rows, req, grown, exclusions, split(cells, f))
            earlier |= orbit

    def search(self, s):
        # Merge adjacent layers down to k: interval images remain intervals,
        # and the graph is unchanged. Then retain just one facet at each
        # endpoint: supports can lose only endpoints, and edges only disappear.
        # Thus singleton endpoints suffice. Their sole invariant under ground
        # relabeling is overlap s. Unused vertices are allowed; no connectivity
        # or graph-distance condition is imposed.
        a = (1 << self.r) - 1
        d = ((1 << s) - 1) | (((1 << (self.r - s)) - 1) << self.r)
        first = 1 << self.facets.index(a)
        last = 1 << self.facets.index(d)
        state = self.place(([0] * self.m, 0, self.full), first)
        state = self.place(state, last)
        if state is None:
            return
        layers = [first] + [0] * (self.k - 2) + [last]
        need = [()] + [(self.supersets(a & d),)] * (self.k - 2) + [()]
        cells = split(split((self.ground,), a), d)
        yield from self.dfs(layers, need, state, [0] * self.k, cells)


class Job:
    def __init__(self, p, s):
        self.p, self.s = p, s
        self.walk = p.search(s)
        self.nodes = 0
        self.done = False
        # Estimate cost from the initial obligation common to all middle
        # layers. Put immediately impossible capacity tests first.
        n = pop(p.supersets((1 << s) - 1)) - 2
        middle = p.k - 2
        self.cost = (0 if n < middle else n ** middle,
                     middle * len(p.facets), p.r, p.m, s)


def search(jobs):
    # The paper gives no m cutoff. Include its ranks systematically and
    # extend to rank 5, outside the reported random tests. Rank 1 is proved.
    for r, largest_m in ((2, 12), (3, 9), (4, 9), (5, 9)):
        for m in range(r + 1, largest_m + 1):
            check()
            p = Problem(m, r)
            for s in range(max(0, 2 * r - m), r):
                check()
                jobs.append(Job(p, s))

    jobs.sort(key=lambda j: j.cost)
    quantum = 32
    # Resume DFS rather than restarting. Cheap subcases go first in each
    # sweep, but one hard subcase cannot consume the entire initial budget.
    while True:
        check()
        pending = False
        for job in jobs:
            check()
            if job.done:
                continue
            pending = True
            for _ in range(quantum):
                check()
                try:
                    item = next(job.walk)
                except StopIteration:
                    job.done = True
                    break
                if item is not None:
                    return job.p, item
                job.nodes += 1
        if not pending:
            return None
        quantum = min(2048, 2 * quantum)


def decode(p, layers):
    rows = []
    for layer in layers:
        check(VERIFY_END)
        row = []
        for b in bits(layer, VERIFY_END):
            f = p.facets[b.bit_length() - 1]
            row.append([v for v in range(p.m) if f & (1 << v)])
        rows.append(row)
    return {"m": p.m, "r": p.r, "layers": rows}


def verify(w):
    # Independent definition-level verification on the serialized form.
    # No search masks, endpoint normalization, or intersection shortcut.
    m, r, rows = w["m"], w["r"], w["layers"]
    if type(m) is not int or type(r) is not int or not m >= r >= 1:
        return False
    if len(rows) <= m - r + 1:
        return False

    seen, graph, layers = set(), set(), []
    for row in rows:
        check(VERIFY_END)
        if not row:
            return False
        layer = []
        for raw in row:
            check(VERIFY_END)
            if len(raw) != r or any(type(v) is not int or not 0 <= v < m for v in raw):
                return False
            f = frozenset(raw)
            if len(f) != r or f in seen:
                return False
            seen.add(f)
            layer.append(f)
            for pair in combinations(sorted(f), 2):
                check(VERIFY_END)
                graph.add(pair)
        layers.append(layer)

    for size in range(1, r + 1):  # Larger subsets necessarily occur nowhere.
        check(VERIFY_END)
        for vertices in combinations(range(m), size):
            check(VERIFY_END)
            s = frozenset(vertices)
            previous = None
            for i, layer in enumerate(layers):
                check(VERIFY_END)
                for f in layer:
                    check(VERIFY_END)
                    if s <= f:
                        if previous is not None and i != previous + 1:
                            return False
                        previous = i
                        break

    for f in seen:
        check(VERIFY_END)
        for v in range(m):
            check(VERIFY_END)
            if v in f:
                continue
            for pair in combinations(sorted(f | {v}), 2):
                check(VERIFY_END)
                if pair not in graph:
                    break
            else:
                return False
    return True


def coverage(jobs):
    exhausted = sorted((j.p.m, j.p.r, j.s) for j in jobs if j.done)
    unfinished = sorted((j.p.m, j.p.r, j.s, j.nodes) for j in jobs if not j.done)
    compact = lambda x: json.dumps(x, separators=(",", ":"))
    return ("Ground labels 0..m-1, k=m-r+2; s is the overlap of normalized "
            "singleton endpoints. Exhausted (m,r,s)=" + compact(exhausted)
            + "; unfinished (m,r,s,DFS node entries)=" + compact(unfinished)
            + "; no exhaustive claim for unfinished or unlisted subcases.")


def main():
    jobs = []
    status, witness = "error", None
    try:
        try:
            candidate = search(jobs)
        except Deadline:
            status = "none_found"
            note = "The search deadline was reached without a counterexample."
        else:
            if candidate is None:
                status = "none_found"
                note = "Every scheduled subcase was exhausted without a counterexample."
            else:
                w = decode(*candidate)
                if not verify(w):
                    raise ValueError("independent verification rejected the candidate")
                status, witness = "counterexample", w
                note = "Direct verification confirmed every hypothesis and the strict layer-count violation."
    except Deadline:
        note = "The candidate could not be independently verified before the verification deadline."
    except Exception as exc:
        note = "The computation failed with {}: {}.".format(type(exc).__name__, exc)

    print(json.dumps({"status": status, "checked": coverage(jobs),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
