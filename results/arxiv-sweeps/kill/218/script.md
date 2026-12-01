```python
import time

START = time.monotonic_ns()  # Integer reading of the monotonic wall clock.
SECOND = 10**9
SEARCH_END = START + 845 * SECOND
HARD_END = START + 878 * SECOND  # Leave time for cleanup and JSON output.

import json
from collections import deque
from functools import lru_cache
from math import comb, gcd


class Limit(Exception):
    pass


class Hamiltonian(Exception):
    pass


def clock(deadline):
    if time.monotonic_ns() >= deadline:
        raise Limit("wall-time limit")


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Strict reading: rotations only, not reflections or complements; a short
# orbit is one vertex, not grounds for exclusion. Adjacency is existential
# and simple. A Hamilton cycle must close and span the entire specified band.
def even_count(n, lo, hi):
    total = 0
    for shift in range(n):
        g = gcd(shift, n)
        repeat = n // g
        for w in range(lo, hi + 1):
            if w % 2 == 0 and w % repeat == 0:
                total += comb(g, w // repeat)
    require(total % n == 0, "nonintegral orbit count")
    return total // n


def even_reps(n, lo, hi, deadline):
    # Binary necklace recursion: p is the current period candidate.
    # Accept p dividing n, not just p == n. Stream in lexicographic order.
    a = [0] * (n + 1)

    def visit(t, p, x, w):
        clock(deadline)
        if w > hi or w + n - t + 1 < lo:
            return
        if t > n:
            if n % p == 0 and w % 2 == 0:
                yield x
            return
        b = a[t - p]
        a[t] = b
        yield from visit(t + 1, p, 2 * x + b, w + b)
        if b == 0:
            a[t] = 1
            yield from visit(t + 1, t, 2 * x + 1, w + 1)

    yield from visit(1, 1, 0, 0)


def graph_operations(n, lo, hi):
    mask = (1 << n) - 1

    def least(x):
        d = x | (x << n)
        # A nonconstant least rotation begins at a zero run, with its
        # preceding one at the low bit. Prefer >=3 leading zeros if possible.
        starts = x & ~(d >> (n - 1))
        if not starts:
            return x
        longer = starts & ~((d >> (n - 2)) | (d >> (n - 3)))
        s = longer or starts
        best = mask
        while s:  # At most n <= 25 iterations.
            bit = s & -s
            best = min(best, (d >> (bit.bit_length() - 1)) & mask)
            s -= bit
        return best

    @lru_cache(maxsize=49152)
    def neighbors(x):
        w = x.bit_count()
        bits = (x if w > lo else 0) | ((mask ^ x) if w < hi else 0)
        out = set()
        while bits:  # At most 25 flips; flipping commutes with rotation.
            bit = bits & -bits
            out.add(least(x ^ bit))
            bits -= bit
        return tuple(out)

    return least, neighbors


class Search:
    # Only the current partial factor and linear-size scratch data are kept.
    # No catalogue of words, graph edges, matchings, or orderings is built.
    def __init__(self, n, ell, left_count, deadline):
        self.n = n
        self.lo = n // 2 + 1 - ell
        self.hi = n // 2 + ell
        self.left_count = left_count
        self.deadline = deadline
        self.least, self.neighbors = graph_operations(n, self.lo, self.hi)
        self.mate = {}
        self.banned = set()  # (even endpoint, odd endpoint)
        self.holes = set()
        self.processed = self.nodes = self.proof_units = 0
        self.phase = "initial factor"

    def tick(self):
        clock(self.deadline)

    def reserve_proof(self, units):
        self.proof_units += units
        if self.proof_units > 150000:
            raise Limit("explicit certificate size cap")

    def augment(self, root):
        # Unit-capacity edges, capacity two at each vertex. Search the
        # alternating residual graph from one deficient even vertex.
        m = self.mate
        left = {root: None}
        right = {}
        queue = deque([root])
        while queue:
            self.tick()
            x = queue.popleft()
            for y in self.neighbors(x):
                if y in right or y in m[x] or (x, y) in self.banned:
                    continue
                right[y] = x
                if len(m.get(y, ())) < 2:
                    while True:
                        self.tick()
                        x = right[y]
                        old = left[x]
                        if old is not None:
                            m[x].remove(old)
                            m[old].remove(x)
                        m[x].append(y)
                        m.setdefault(y, []).append(x)
                        if old is None:
                            return None
                        y = old
                for z in m[y]:
                    if z not in left:
                        left[z] = y
                        queue.append(z)

        # Reachability gives 2|left| > 2|right| + e(left, outside right).
        self.reserve_proof(3 + len(left) + len(right))
        return {"cut": [list(left), list(right)]}

    def ring(self, start):
        prev, x = None, start
        while True:
            self.tick()
            yield x
            a, b = self.mate[x]
            prev, x = x, (b if a == prev else a)
            if x == start:
                return

    def spanning_check(self):
        self.phase = "checking spanning cycle"
        start = next(iter(self.mate))
        prev = None
        count = 0
        for x in self.ring(start):
            self.tick()
            require(self.lo <= x.bit_count() <= self.hi and self.least(x) == x,
                    "invalid factor vertex")
            if prev is not None:
                require(prev in self.mate[x] and self.adjacent(prev, x),
                        "invalid cycle edge")
            prev = x
            count += 1
            require(count <= 2 * self.left_count, "cycle walk did not close")
        require(count == 2 * self.left_count and prev in self.mate[start]
                and self.adjacent(prev, start), "cycle is not spanning and closed")
        raise Hamiltonian

    def adjacent(self, a, b):
        for _ in range(self.n):
            if (a ^ b).bit_count() == 1:
                return True
            b = (b >> 1) | ((b & 1) << (self.n - 1))
        return False

    def switch_at(self, x, label):
        for d in self.neighbors(x):
            if label[d] == label[x] or (x, d) in self.banned:
                continue
            for c in self.mate[d]:
                for b in self.mate[x]:
                    if (c, b) not in self.banned and b in self.neighbors(c):
                        return b, c, d
        return None

    def join_or_split(self):
        self.phase = "joining factor cycles"
        m = self.mate
        label, size = {}, {}
        for x in m:
            self.tick()
            if x not in label:
                k = 0
                for y in self.ring(x):
                    self.tick()
                    label[y] = x
                    k += 1
                size[x] = k

        while len(size) > 1:
            self.tick()
            changed = False
            for x in m:
                self.tick()
                if x.bit_count() % 2:
                    continue
                switch = self.switch_at(x, label)
                if switch is None:
                    continue
                b, c, d = switch
                small, large = label[x], label[d]
                if size[small] > size[large]:
                    small, large = large, small
                for v in self.ring(small):
                    self.tick()
                    label[v] = large
                size[large] += size.pop(small)
                m[x][m[x].index(b)] = d
                m[b][m[b].index(x)] = c
                m[c][m[c].index(d)] = b
                m[d][m[d].index(c)] = x
                changed = True
                if len(size) == 1:
                    break
            if not changed:
                break

        if len(size) == 1:
            self.spanning_check()

        first = small = next(iter(size))
        for v in size:
            self.tick()
            if size[v] < size[small]:
                small = v
        outside = first
        if outside == small:
            it = iter(size)
            next(it)
            outside = next(it)
        self.reserve_proof(4 + size[small])
        return list(self.ring(small)), outside

    def connected_factor(self, depth):
        self.tick()
        if depth > 64:
            raise Limit("active branch depth cap")
        self.nodes += 1
        self.phase = "repairing constrained factor"
        while self.holes:
            self.tick()
            u = next(iter(self.holes))
            while len(self.mate[u]) < 2:
                self.tick()
                cut = self.augment(u)
                if cut is not None:
                    return cut
            self.holes.remove(u)

        cycle, outside = self.join_or_split()
        # A connected spanning factor must omit some edge of this proper
        # cycle. All branches must be refuted; unsuccessful joins prove nothing.
        children = []
        for i, a in enumerate(cycle):
            self.tick()
            b = cycle[i - 1]
            u, v = (b, a) if a.bit_count() % 2 else (a, b)
            edge = (u, v)
            require(edge not in self.banned, "split on a forbidden edge")
            self.banned.add(edge)
            if v in self.mate[u]:
                self.mate[u].remove(v)
                self.mate[v].remove(u)
                self.holes.add(u)
            try:
                children.append(self.connected_factor(depth + 1))
            finally:
                self.banned.remove(edge)
        return {"cycle": cycle, "outside": outside, "children": children}

    def run(self):
        # Complementation is a bijection between the parity sides, NOT a
        # vertex identification. Thus saturating the even side saturates both.
        if 2 * self.left_count > 1400000:
            raise Limit("working vertex cap")
        for u in even_reps(self.n, self.lo, self.hi, self.deadline):
            self.tick()
            require(u not in self.mate, "duplicate even representative")
            row = self.mate[u] = []
            for v in self.neighbors(u):
                if len(self.mate.get(v, ())) < 2:
                    row.append(v)
                    self.mate.setdefault(v, []).append(u)
                    if len(row) == 2:
                        break
            while len(row) < 2:
                self.tick()
                cut = self.augment(u)
                if cut is not None:
                    return cut
            self.processed += 1
        require(self.processed == self.left_count
                and len(self.mate) == 2 * self.left_count, "factor count mismatch")
        return self.connected_factor(0)


def verify_refutation(witness, deadline):
    # Independent checker: fixed-width strings, literal rotations and flips.
    # No search-side graph, orbit counter, matching, or residual data is used.
    n, ell = witness["n"], witness["ell"]
    require(type(n) is int and n >= 5 and n % 2 == 1 and type(ell) is int
            and 1 <= ell <= (n - 1) // 2, "out-of-domain witness")
    lo, hi = (n + 1) // 2 - ell, (n - 1) // 2 + ell
    forbidden = set()

    def canonical(s):
        return min(s[j:] + s[:j] for j in range(n))

    def word(v):
        require(type(v) is int and 0 <= v < (1 << n), "bad vertex label")
        s = format(v, "0%db" % n)
        require(lo <= s.count("1") <= hi and s == canonical(s),
                "vertex is not an in-band least rotation")
        return s

    def flips(s):
        out = set()
        for i, ch in enumerate(s):
            t = s[:i] + ("0" if ch == "1" else "1") + s[i + 1:]
            if lo <= t.count("1") <= hi:
                out.add(int(canonical(t), 2))
        return out

    def key(a, b):
        return (a, b) if a < b else (b, a)

    def visit(node):
        clock(deadline)
        if "cut" in node:
            aa, bb = node["cut"]
            A, B = set(), set()
            for seq, side, parity in ((aa, A, 0), (bb, B, 1)):
                for v in seq:
                    clock(deadline)
                    require(word(v).count("1") % 2 == parity and v not in side,
                            "bad parity cut")
                    side.add(v)
            crossing = 0
            for a in A:
                clock(deadline)
                for b in flips(word(a)):
                    if b not in B and key(a, b) not in forbidden:
                        crossing += 1
            # Every degree-two factor needs 2|A| incidences. At most 2|B|
            # can end in B, and each other allowed edge can be used only once.
            require(2 * len(A) > 2 * len(B) + crossing, "cut does not refute")
            return

        cycle, children = node["cycle"], node["children"]
        outside = node["outside"]
        word(outside)
        require(len(cycle) >= 3 and len(children) == len(cycle),
                "incomplete subtour split")
        seen = set()
        for i, a in enumerate(cycle):
            clock(deadline)
            b = cycle[i - 1]
            require(a != outside and a not in seen and b in flips(word(a))
                    and key(a, b) not in forbidden, "invalid proper subtour")
            seen.add(a)
        for i, child in enumerate(children):
            clock(deadline)
            edge = key(cycle[i - 1], cycle[i])
            forbidden.add(edge)
            visit(child)
            forbidden.remove(edge)

    visit(witness["certificate"])
    clock(deadline)


def main():
    records = []
    prefix = ("Entries are (n,ell): verdict [even classes fully processed in "
              "initial lexicographic pass/total; connectivity search nodes]. ")
    status, witness = "none_found", None
    note = "Only settled pairs have a verdict; an unfinished search is not a refutation."
    active = None
    try:
        cases = []
        for n in (21, 23, 25):
            for ell in range(2, n // 2):
                count = even_count(n, n // 2 + 1 - ell, n // 2 + ell)
                cases.append((count, n, ell))
        cases.sort()  # Exact graph order is twice count; smallest graphs first.
        for i, (count, n, ell) in enumerate(cases):
            now = time.monotonic_ns()
            if now >= SEARCH_END:
                break
            # Share remaining time so one difficult pair cannot starve the rest.
            deadline = now + (SEARCH_END - now) // (len(cases) - i)
            active = (n, ell)
            search = Search(n, ell, count, deadline)
            try:
                proof = search.run()
                search.phase = "independent certificate verification"
                candidate = {"n": n, "ell": ell, "certificate": proof}
                verify_refutation(candidate, HARD_END)
                status, witness, verdict = "counterexample", candidate, "non-Hamiltonian"
                note = "The independently checked cut/subtour certificate excludes every spanning cycle."
            except Hamiltonian:
                verdict = "Hamiltonian"
            except Limit as exc:
                verdict = "unfinished during %s (%s)" % (search.phase, exc)
            records.append("(%d,%d): %s [%d/%d; %d]"
                           % (n, ell, verdict, search.processed, count, search.nodes))
            search.neighbors.cache_clear()
            del search
            active = None
            if witness is not None:
                break
    except Exception as exc:
        status, witness = "error", None
        note = "Search failed at %s with %s: %s." % (active, type(exc).__name__, exc)
    return {"status": status, "checked": prefix + ("; ".join(records) or "No pair settled."),
            "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
