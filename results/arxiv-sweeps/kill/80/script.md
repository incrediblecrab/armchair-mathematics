```python
import time

START = time.monotonic()
deadline = START + 870  # Leave time for independent verification and JSON output.

import json
from functools import lru_cache


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


def bits(mask):
    while mask:
        tick()
        bit = mask & -mask
        yield bit
        mask ^= bit


def remember_failure(table, key, budget):
    if len(table) >= 4096:
        table.clear()  # Eviction costs time, never correctness.
    table[key] = budget


class Polygon:
    def __init__(self, n):
        self.n = n
        self.edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        self.full = (1 << len(self.edges)) - 1
        self.bit = [[0] * n for _ in range(n)]
        self.incident = [0] * n
        self.cross = []
        for k, (i, j) in enumerate(self.edges):
            tick()
            b = 1 << k
            self.bit[i][j] = self.bit[j][i] = b
            self.incident[i] |= b
            self.incident[j] |= b
            # On every strictly convex point set, precisely alternating
            # endpoints cross. Thus one cyclic order represents all geometries.
            self.cross.append(sum(
                1 << h for h, (u, v) in enumerate(self.edges)
                if i < u < j < v or u < i < v < j
            ))
        self.sym = []
        for off in range(n):
            for sign in (-1, 1):
                tick()
                self.sym.append(tuple(
                    self.bit[(off + sign * i) % n][(off + sign * j) % n]
                    for i, j in self.edges
                ))

    def trees(self, lo, hi):
        tick()
        if lo == hi:
            yield 0
            return
        # v is the greatest neighbor of lo. Vertices beyond v can attach
        # to [lo,v] only at v. Within [lo,v], deleting lo--v leaves two
        # intervals: interleaving components would have intersecting paths.
        # Conversely every such split and three interval trees work uniquely.
        for v in range(lo + 1, hi + 1):
            tick()
            for s in range(lo, v):
                tick()
                for left in self.trees(lo, s):
                    tick()
                    for middle in self.trees(s + 1, v):
                        tick()
                        base = self.bit[lo][v] | left | middle
                        for right in self.trees(v, hi):
                            tick()
                            yield base | right

    def canonical(self, t):
        indices = tuple(b.bit_length() - 1 for b in bits(t))
        for image in self.sym:
            tick()
            if sum(image[k] for k in indices) < t:
                return False
        return True

    @lru_cache(maxsize=1024)
    def exchanges(self, t):
        # For each insertion, compute all legal removals. A removal must
        # break the fundamental cycle AND eliminate every new crossing.
        path = [0] * self.n
        stack = [0]
        while stack:
            tick()
            v = stack.pop()
            for b in bits(t & self.incident[v] & ~path[v]):
                i, j = self.edges[b.bit_length() - 1]
                w = i ^ j ^ v
                path[w] = path[v] | b
                stack.append(w)

        clean = 0
        drops = [0] * len(self.edges)
        for a in bits(self.full ^ t):
            k = a.bit_length() - 1
            hits = self.cross[k] & t
            if hits & (hits - 1):
                continue
            i, j = self.edges[k]
            choices = path[i] ^ path[j]
            if hits:
                choices &= hits
            else:
                clean |= a
            drops[k] = choices
        return clean, drops

    def reach(self, t, goal, slack, limited, once, twice, failed):
        tick()
        # Remaining length budget = number of missing goal edges + slack.
        # Strict reading: the limit follows the transferred token, not the
        # geometric segment. Tokens have no prescribed final destinations.
        missing = goal & ~t
        if twice & ~goal:
            return False  # A frozen token would have to move again.
        if not (missing & (missing - 1)):
            return True  # Equal trees or one legal exchange directly to goal.

        key = (t, once, twice) if limited else t
        if failed.get(key, -1) >= slack:
            return False
        clean, drops = self.exchanges(t)
        if not (missing & ~clean):
            # The union is plane. Insert missing edges one by one, removing
            # a non-goal edge from each cycle; each such token moves once.
            return True

        other = self.full & ~(goal | t) if slack else 0
        for off_goal, additions in ((0, missing), (1, other)):
            tick()
            for a in bits(additions):
                choices = drops[a.bit_length() - 1] & ~twice
                if slack == off_goal:
                    choices &= ~goal
                if limited and off_goal:
                    choices &= ~once  # Do not freeze a token outside goal.
                for r in bits(choices):
                    cost = off_goal + bool(r & goal)
                    one, two = once, twice
                    if limited:
                        if r & once:
                            one ^= r
                            two |= a
                        else:
                            one |= a
                    if self.reach(t ^ r ^ a, goal, slack - cost, limited,
                                  one, two, failed):
                        return True
        remember_failure(failed, key, slack)
        return False

    def suspect_distance(self, initial, goal):
        k = (goal & ~initial).bit_count()
        # Each endpoint can reach a fixed hull-boundary path monotonically:
        # its missing edges cross nothing. Reverse the second path.
        for slack in range(2 * (self.n - 1) - k + 1):
            tick()
            if slack >= 2:
                if self.reach(initial, goal, slack, True, 0, 0, {}):
                    return None  # All smaller unrestricted budgets failed.
            if self.reach(initial, goal, slack, False, 0, 0, {}):
                # With <=1 extra flip there is no deficit-increasing step
                # and at most one neutral step. Every other move takes a
                # non-goal edge into the goal, so no token can move thrice.
                return None if slack < 2 else k + slack
        raise RuntimeError("no path within the proved hull-path bound")

    def edge_list(self, t):
        return [list(self.edges[b.bit_length() - 1]) for b in bits(t)]


def verify(w):
    # Independent checker: integer orientations, explicit graph traversal,
    # explicit token identities, and depth-bounded enumeration of exchanges.
    pts = w["points"]
    n = len(pts)
    if n < 3:
        raise ValueError("too few vertices")

    def orient(i, j, k):
        x, y = pts[i]
        u, v = pts[j]
        p, q = pts[k]
        return (u - x) * (q - y) - (v - y) * (p - x)

    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    crosses = {}
    for i, j in edges:
        tick()
        for k in range(j + 1, n):
            tick()
            if orient(i, j, k) <= 0:
                raise ValueError("vertices not in strictly convex CCW order")
        # Positive orientation of every increasing triple implies that
        # every cyclic boundary edge strictly supports all other vertices.
        hit = set()
        for p, q in edges:
            tick()
            if (orient(i, j, p) * orient(i, j, q) < 0 and
                    orient(p, q, i) * orient(p, q, j) < 0):
                hit.add((p, q))
        crosses[i, j] = hit

    @lru_cache(maxsize=512)
    def plane_tree(t):
        tick()
        if len(t) != n - 1:
            return False
        adj = [[] for _ in range(n)]
        for e in t:
            tick()
            if e not in crosses or not crosses[e].isdisjoint(t):
                return False
            i, j = e
            adj[i].append(j)
            adj[j].append(i)
        seen = {0}
        stack = [0]
        while stack:
            tick()
            for j in adj[stack.pop()]:
                tick()
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        return len(seen) == n  # Connected with n-1 distinct edges.

    start = tuple(map(tuple, w["I"]))
    goal = frozenset(map(tuple, w["F"]))
    if (len(start) != n - 1 or len(w["F"]) != n - 1 or
            not plane_tree(frozenset(start)) or not plane_tree(goal)):
        raise ValueError("invalid witness endpoint")

    def can_reach(budget, capped):
        failed = {}

        def visit(loc, counts, left):
            tick()
            t = frozenset(loc)
            need = len(goal - t)
            if need > left:
                return False
            if need == 0:
                return True
            key = (loc, counts) if capped else t
            if failed.get(key, -1) >= left:
                return False
            for token, old in enumerate(loc):
                tick()
                if capped and counts[token] == 2:
                    continue
                for new in edges:
                    tick()
                    if new in t:
                        continue
                    if need + (old in goal) - (new in goal) > left - 1:
                        continue
                    nxt = loc[:token] + (new,) + loc[token + 1:]
                    if not plane_tree(frozenset(nxt)):
                        continue
                    moved = counts
                    if capped:
                        moved = (counts[:token] + (counts[token] + 1,) +
                                 counts[token + 1:])
                    if visit(nxt, moved, left - 1):
                        return True
            remember_failure(failed, key, left)
            return False

        return visit(start, (0,) * len(start), budget)

    d = w["unrestricted_distance"]
    if not can_reach(d, False) or can_reach(d - 1, False):
        raise ValueError("independent unrestricted distance disagrees")
    if can_reach(d, True):
        raise ValueError("independent checker found a token-bounded shortest path")


def run():
    global deadline
    full, n, count, last = 2, 3, 0, None
    verifying = False

    def result(status, witness, note):
        checked = (f"All convex point sets and all ordered endpoint pairs for "
                   f"3 <= n <= {full}" if full >= 3 else "No complete sizes")
        if n > full:
            checked += (
                f"; n={n}: first {count} pairs in trees(0,n-1) stream order "
                "(outer I dihedral-minimal, inner F mask >= I, bit indices "
                "lexicographic in the endpoint pair), including equivalents "
                "under common dihedral relabeling and reversal"
            )
            if last is not None:
                checked += f"; last zero-based raw tree ranks (I,F)={last}"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # The supplied evidence gives no numerical checked range. Start with
        # the suggested small sizes and continue past 7 in increasing order.
        for n in range(3, 17):
            count, last = 0, None
            tick()
            board = Polygon(n)
            for i, initial in enumerate(board.trees(0, n - 1)):
                tick()
                if not board.canonical(initial):
                    continue
                for j, goal in enumerate(board.trees(0, n - 1)):
                    tick()
                    # Reversing a sequence preserves each token's total moves
                    # after a bijective renaming. The minimum mask among both
                    # endpoint orbits can therefore always be placed first.
                    if goal < initial:
                        continue
                    d = board.suspect_distance(initial, goal)
                    if d is not None:
                        verifying = True
                        deadline = START + 890
                        w = dict(points=[[v, v * v] for v in range(n)],
                                 I=board.edge_list(initial),
                                 F=board.edge_list(goal),
                                 unrestricted_distance=d)
                        verify(w)
                        count += 1
                        last = (i, j)
                        return result("counterexample", w,
                                      "Every shortest sequence for this pair moves some token at least three times.")
                    count += 1
                    last = (i, j)
            full = n
            Polygon.exchanges.cache_clear()
        return result("none_found", None, "The configured sizes were exhausted without a counterexample.")
    except TimeUp:
        if verifying:
            return result("error", None, "Independent verification timed out and the pending pair was not counted.")
        return result("none_found", None, "The wall-time cutoff was reached without a verified counterexample.")
    except Exception as exc:
        return result("error", None, f"Computation failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
