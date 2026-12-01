```python
from time import monotonic

START = monotonic()
DEADLINE = START + 825  # Reserve time for independent verification.
VERIFY_DEADLINE = START + 885

import json
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial


class OutOfTime(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise OutOfTime


def connected(rows):
    seen = 1
    while True:
        tick()
        new = seen
        for i, row in enumerate(rows):
            if seen & (1 << i):
                new |= row
        if new == seen:
            return seen == (1 << len(rows)) - 1
        seen = new


def graphs(n, edges, q, m):
    """Graphs whose complement has maximum degree q and exactly m edges."""
    for missing in combinations(range(len(edges)), m):
        tick()
        a = [0] * n
        for e in missing:
            i, j = edges[e]
            a[i] |= 1 << j
            a[j] |= 1 << i
        deg = tuple(bin(row).count("1") for row in a)
        if deg[0] != q or any(deg[i] < deg[i + 1] for i in range(n - 1)):
            continue
        rows = tuple(((1 << n) - 1) ^ (1 << i) ^ a[i] for i in range(n))
        if not connected(rows):
            continue

        # Among nonincreasing complement-degree orders, keep the one with
        # lexicographically largest upper-triangle complement bit string.
        canonical = True
        for p in permutations(range(n)):
            tick()
            if any(deg[i] != deg[p[i]] for i in range(n)):
                continue
            for i, j in edges:
                old = (a[i] >> j) & 1
                new = (a[p[i]] >> p[j]) & 1
                if old != new:
                    canonical = old > new
                    break
            if not canonical:
                break
        if canonical:
            yield missing, rows


def cases():
    # c=0 covers the entire strict surplus by integrality. At equality,
    # D=n-1 iff d=1. In that case invert configurations if necessary to
    # put K_n on the image side. Route the desired token to a spanning-tree
    # leaf, fix it, and delete the leaf. The total cost is <= n(n-1)/2
    # from ANY start to ANY target. Reversal on P_n attains this by inversion
    # count, so even the worst ratio for this degree class is known exactly.
    for n in range(2, 9):
        tick()
        edges = tuple(combinations(range(n), 2))
        for d in range(1, n):
            for D in range(d, n):
                tick()
                if 2 * d + 3 * D != 3 * n - 1 or D == n - 1:
                    continue
                q, s = n - 1 - d, n - 1 - D
                hi, hj = n * q // 2, n * s // 2
                # Smaller orders first; within a degree pair try the densest
                # pairs first. No collection of graphs or graph pairs is kept.
                for total in range(q + s, hi + hj + 1):
                    tick()
                    for m in range(max(q, total - hj), min(hi, total - s) + 1):
                        tick()
                        k = total - m
                        if d == D and m > k:
                            continue
                        for mx, X in graphs(n, edges, q, m):
                            tick()
                            for my, Y in graphs(n, edges, s, k):
                                tick()
                                # FS(X,Y) -> FS(Y,X) by inversion.
                                if d == D and m == k and mx > my:
                                    continue
                                yield (n, d, D, mx, my), X, Y


@lru_cache(maxsize=192)
def cycle_info(p):
    labels = [-1] * len(p)
    cycles = 0
    for i in range(len(p)):
        if labels[i] < 0:
            j = i
            while labels[j] < 0:  # At most eight iterations.
                labels[j] = i
                j = p[j]
            cycles += 1
    return len(p) - cycles, tuple(labels)


class Ball:
    """Exact queries 'distance from this source <= k?', in bounded space."""

    def __init__(self, X, Y, source):
        self.n = n = len(X)
        self.identity = tuple(range(n))
        self.edges = tuple((i, j) for i, j in combinations(range(n), 2)
                           if X[i] & (1 << j))
        # Rename tokens by their positions at the source, making it identity.
        self.ok = tuple(tuple(bool(Y[u] & (1 << v)) for v in source)
                        for u in source)
        self.cap = min(512, n ** 3)
        self.memo = {}
        self.near = {self.identity: 0}
        self.floor = 0
        self.closed = False
        queue = deque([self.identity])
        while queue:
            tick()
            p = queue.popleft()
            h = self.near[p]
            for z in self.moves(p):
                if z in self.near:
                    continue
                self.near[z] = h + 1
                if len(self.near) == self.cap:
                    # All vertices through depth h are known; depth h+1
                    # may be partial, but every stored distance is exact.
                    self.floor = h
                    return
                queue.append(z)
        self.closed = True

    def moves(self, p, labels=None, split=True):
        for i, j in self.edges:  # At most 28 edges.
            if labels is not None and (labels[i] == labels[j]) != split:
                continue
            if self.ok[p[i]][p[j]]:
                z = list(p)
                z[i], z[j] = z[j], z[i]
                yield tuple(z)

    def midpoint(self, p, q, k):
        # Rare long-radius fallback: logarithmic stack depth, streamed
        # midpoints, and no path or visited set of length n!.
        tick()
        if p == q:
            return True
        if k <= 1:
            return k == 1 and any(z == q for z in self.moves(p))
        left = k // 2
        for mid in permutations(self.identity):
            tick()
            if self.midpoint(p, mid, left) and self.midpoint(mid, q, k - left):
                return True
        return False

    def contains(self, p, k):
        tick()
        known = self.near.get(p)
        if known is not None:
            return known <= k
        if self.closed or k <= self.floor:
            return False
        if k > self.n ** 2:
            return self.midpoint(p, self.identity, k)

        # Unrestricted transposition distance is n minus the cycle count.
        # Each swap changes it by exactly one, also fixing distance parity.
        h, labels = cycle_info(p)
        if k < h:
            return False
        k -= (k - h) % 2
        key = (p, k)
        if key in self.memo:
            return self.memo[key]
        found = False
        for split in (True, False):
            if not split and k == h:
                break
            for z in self.moves(p, labels, split):
                if self.contains(z, k - 1):
                    found = True
                    break
            if found:
                break
        if len(self.memo) >= self.cap:
            self.memo.clear()
        self.memo[key] = found
        return found


def twin_classes(rows):
    groups = []
    for i in range(len(rows)):
        for group in groups:
            j = group[0]
            if not ((rows[i] ^ rows[j]) & ~((1 << i) | (1 << j))):
                group.append(i)
                break
        else:
            groups.append([i])
    return groups


def diameter(X, Y, identity_ecc):
    n = len(X)
    identity = tuple(range(n))
    xs, ys = twin_classes(X), twin_classes(Y)
    color = {v: c for c, group in enumerate(ys) for v in group}

    def normal(p):
        # Transposing twins is an automorphism. Sort target classes within
        # source twin classes, then canonically assign names within each
        # target class. These operations preserve source eccentricity.
        c = [color[v] for v in p]
        for group in xs:
            ordered = sorted(c[i] for i in group)
            for i, value in zip(group, ordered):
                c[i] = value
        used = [0] * len(ys)
        result = []
        for value in c:
            result.append(ys[value][used[value]])
            used[value] += 1
        return tuple(result)

    best = identity_ecc
    first = normal(identity)
    limit = factorial(n) - 1
    for source in permutations(identity):
        tick()
        if source == first or source != normal(source):
            continue
        ball = Ball(X, Y, source)
        for target in permutations(identity):
            tick()
            while not ball.contains(target, best):
                tick()
                if best == limit:
                    raise RuntimeError("diameter search contradicted connectivity")
                best += 1
    return best


def edge_list(rows):
    return [[i, j] for i, j in combinations(range(len(rows)), 2)
            if rows[i] & (1 << j)]


def verify_cut(w, side):
    # Independent cut verifier. Treat side as an UNTRUSTED proposed coloring,
    # not a distance result. Any fixed coloring passing these tests proves
    # disconnection. Regenerating colors on demand avoids saving n! bits.
    n = w["n"]
    if n < 2:
        raise ValueError("invalid graph order")

    def adjacency(edges):
        adj = [set() for _ in range(n)]
        for i, j in edges:
            tick()
            if not 0 <= i < j < n or j in adj[i]:
                raise ValueError("invalid simple undirected edge list")
            adj[i].add(j)
            adj[j].add(i)
        seen, stack = {0}, [0]
        while stack:
            tick()
            for v in adj[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            raise ValueError("disconnected input graph")
        return adj

    X, Y = adjacency(w["X_edges"]), adjacency(w["Y_edges"])
    d, D = sorted((min(map(len, X)), min(map(len, Y))))
    if (d, D) != (w["d"], w["D"]) or 2 * d + 3 * D != 3 * n - 1:
        raise ValueError("wrong degree stratum")
    a, b = tuple(w["identity"]), tuple(w["unreachable"])
    if a != tuple(range(n)) or sorted(b) != list(a) or not side(a) or side(b):
        raise ValueError("invalid separated endpoints")

    size = 0
    for p in permutations(range(n)):
        tick()
        if not side(p):
            continue
        size += 1
        for i, j in combinations(range(n), 2):
            tick()
            if j in X[i] and p[j] in Y[p[i]]:
                neighbor = list(p)
                neighbor[i], neighbor[j] = p[j], p[i]
                if not side(tuple(neighbor)):
                    raise ValueError("legal move crosses the proposed cut")
    if size != w["closed_set_size"] or not 0 < size < factorial(n):
        raise ValueError("invalid cut size")


def search(progress):
    global DEADLINE
    for tag, X, Y in cases():
        tick()
        n, d, D, _, _ = tag
        progress["current"] = tag
        progress["phase"] = "identity search incomplete"
        identity = tuple(range(n))
        N = factorial(n)
        ball = Ball(X, Y, identity)
        previous = -1

        # In a connected instance an n-cycle is at least n-1 swaps away.
        # A non-full ball alone is NOT evidence of disconnection: wait for
        # a plateau of two consecutive exact ball sizes or BFS exhaustion.
        for r in range(n - 1, N):
            tick()
            size = 0
            outside = None
            for p in permutations(identity):
                tick()
                if ball.contains(p, r):
                    size += 1
                elif outside is None:
                    outside = p
            if size == N:
                break
            if size == previous or (ball.closed and size == len(ball.near)):
                progress["phase"] = "cut verification incomplete"
                w = {
                    "n": n, "d": d, "D": D,
                    "X_edges": edge_list(X), "Y_edges": edge_list(Y),
                    "identity": identity, "unreachable": outside,
                    "identity_ball_radius": r, "closed_set_size": size,
                }
                DEADLINE = VERIFY_DEADLINE
                verify_cut(w, lambda p: ball.contains(p, r))
                progress["phase"] = "disconnection independently verified"
                return w
            previous = size
        else:
            raise RuntimeError("identity ball did not stabilize")

        progress["phase"] = "connected, identity eccentricity %d, diameter incomplete" % r
        diam = diameter(X, Y, r)
        # Strict reading: ONE absolute constant for all n and graph pairs.
        # No finite connected instance's ratio alone can refute big-O.
        ratio = Fraction(d * diam, n * n)
        if progress["max"] is None or ratio > progress["max"]:
            progress["max"] = ratio
        progress["done"] += 1
        progress["last"] = tag
        progress["current"] = None
    return None


def main():
    progress = dict(done=0, last=None, current=None, phase="", max=None)
    witness = None
    try:
        witness = search(progress)
        if witness is None:
            status = "none_found"
            note = "The specified finite search was exhausted without a counterexample."
        else:
            status = "counterexample"
            note = "A proper move-closed set separates the displayed bijections, so the stated c=0 result is optimal."
    except (OutOfTime, KeyboardInterrupt) as exc:
        if progress["phase"] == "cut verification incomplete":
            status = "error"
            note = "Cut verification was interrupted before a witness could be certified."
        else:
            status = "none_found"
            why = "the time limit" if isinstance(exc, OutOfTime) else "an interrupt"
            note = "The search stopped at %s without a verified counterexample." % why
    except Exception as exc:
        status = "error"
        note = "Computation failed with %s: %s." % (type(exc).__name__, exc)

    checked = (
        "At equality, all d=1 pairs for every n>=2 by leaf routing, with exact "
        "worst ratio (n-1)/(2n) attained on P_n versus K_n. Numerically: first "
        "%d noncomplete canonical pairs for 2<=n<=8 with both connectivity and "
        "diameter finished; order is (n,d,D,total missing edges,X missing-edge "
        "count,X missing-index tuple,Y missing-index tuple), indexing vertex "
        "pairs lexicographically from 0; last (n,d,D,X tuple,Y tuple)=%s; "
        "maximum exact numerical ratio=%s"
        % (progress["done"], progress["last"], progress["max"])
    )
    if progress["current"] is not None:
        checked += "; additional pair %s: %s" % (progress["current"], progress["phase"])
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
