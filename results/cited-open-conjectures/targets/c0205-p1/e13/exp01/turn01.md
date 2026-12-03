```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial
from time import monotonic

import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()
ALL = (1 << 12) - 1
DELETIONS = [sum(1 << v for v in s)
             for k in range(3) for s in combinations(range(12), k)]
assert len(DELETIONS) == 79

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def interval(cnf, lits, lo, hi):
    lits = tuple(lits)
    n = len(lits)
    if lo > hi or lo > n or hi < 0:
        cnf.append([])
        return
    if lo > 0:
        cnf.extend(map(list, combinations(lits, n - lo + 1)))
    if hi < n:
        cnf.extend([[-p for p in t] for t in combinations(lits, hi + 1)])

class Block:
    def __init__(self, h, reverse):
        self.n = n = len(h) - 1
        self.arc = arc = {}
        for i in range(n + 1):
            for j in range(n):
                if i != j:
                    arc[i, j] = len(arc) + 1
        self.deficit = [len(arc) + 1 + j for j in range(n)]
        self.top = self.deficit[-1]
        self.cnf = c = []
        for i, d in enumerate(h):
            interval(c, [p for (u, v), p in arc.items() if u == i],
                     4 - d, 4 + int(reverse) - d)
        for j in range(n):
            col = [p for (u, v), p in arc.items() if v == j]
            interval(c, col + [self.deficit[j]], 3, 3)
        interval(c, self.deficit, 2, 2)
        self.s = Minisat22(bootstrap_with=c)
        self.feasible = self.s.solve()

    @lru_cache(None)
    def rectangles(self, x, room):
        # x is the small witness side. Outside it, the block may reach
        # only L; the other external neighbors are fixed heavy neighbors.
        outside = tuple(j for j in range(self.n) if not (x >> j & 1))
        ans = []
        for L in combinations(outside, min(room, len(outside))):
            forbidden = tuple(p for (i, j), p in self.arc.items()
                              if x >> i & 1 and j in outside and j not in L)
            if self.s.solve(assumptions=[-p for p in forbidden]):
                ans.append(forbidden)
        return tuple(ans)

block = lru_cache(None)(Block)

def side_forms(block_, edges, other_z):
    n = block_.n
    adj = [0] * (n + 1)
    eid = {}
    for e, (i, j) in enumerate(edges):
        adj[i] |= 1 << j
        eid[i, j] = 1 << e
    union = [0] * (2 << n)
    repeated = union.copy()
    forms = {}
    covered = 0
    for x in range(1, len(union)):
        b = x & -x
        prev = x ^ b
        a = adj[b.bit_length() - 1]
        union[x] = union[prev] | a
        repeated[x] = repeated[prev] | (union[prev] & a)
        if not prev:
            continue  # singleton has degree at least four
        ext = union[x]
        if x >> n & 1:
            ext &= ~(1 << other_z)
        private = ext & ~repeated[x]
        room = 3 - ext.bit_count()
        if not private or room < 0:
            continue
        rects = block_.rectangles(x, room)
        if not rects:
            continue
        em = 0
        for i in bits(x):
            for j in bits(adj[i] & private):
                em |= eid[i, j]
        covered |= em
        for rect in rects:
            forms[rect] = forms.get(rect, 0) | em
    return covered, forms

def marked_key(g, root, mark):
    # Rooting at the distinguished tail fixes the two color classes.
    def visit(u, parent):
        children = [visit(v, u) for v in g[u] if v != parent]
        codes = sorted(c for c, a in children)
        aut = 1
        for c, a in children:
            aut *= a
        for m in Counter(codes).values():
            aut *= factorial(m)
        return (u == mark, tuple(codes)), aut
    return visit(root, -1)

def reach(rows, s, u):
    seen = front = 1 << u
    while front:
        out = 0
        for i in bits(front):
            out |= rows[i]
        front = out & ~(s | seen)
        seen |= front
    return seen

def deletion_cuts(rows):
    rev = [0] * 12
    for i, row in enumerate(rows):
        for j in bits(row):
            rev[j] |= 1 << i
    bad = set()
    for s in DELETIONS:
        live = ALL ^ s
        u = (live & -live).bit_length() - 1
        x = reach(rows, s, u)
        if x != live:
            bad.add((x, live ^ x))
        else:
            y = reach(rev, s, u)
            if y != live:
                bad.add((live ^ y, y))
    return bad

def certificate(rows):
    assert not deletion_cuts(rows)
    degrees = [(sum(row >> v & 1 for row in rows), rows[v].bit_count())
               for v in range(12)]
    assert all(not (row >> u & 1) for u, row in enumerate(rows))
    assert all(min(p) >= 3 and p != (3, 3) for p in degrees)
    cert = []
    for u, row in enumerate(rows):
        for v in bits(row):
            minus = rows.copy()
            minus[u] ^= 1 << v
            for s in DELETIONS:
                if s & ((1 << u) | (1 << v)):
                    continue
                x = reach(minus, s, u)
                if not x >> v & 1:
                    cert.append((u, v, s, x))
                    break
            else:
                raise AssertionError(("removable", u, v))
    print("CANDIDATE A=0..4 B=5..10 z=11; bit j means vertex j")
    print("outgoing masks", rows)
    print("degrees (in,out)", degrees, "strong deletion checks", len(DELETIONS))
    print("(tail,head,deleted mask,reachable mask after arc and vertex deletions)", cert)

stats = Counter()
hist = Counter()
example = {}
Bv = (5, 6, 7, 8, 9, 10, 11)
Av = (0, 1, 2, 3, 4, 11)

def joint(bp, bm, edges, fp, fm):
    off = bp.top
    top = off + bm.top
    cnf = bp.cnf.copy()
    cnf.extend([[p + off if p > 0 else p - off for p in c] for c in bm.cnf])
    covers = [[] for _ in edges]
    for forms, delta in ((fp, 0), (fm, off)):
        for rect, em in forms.items():
            top += 1
            for p in rect:
                cnf.append([-top, -(p + delta)])
            for e in bits(em):
                covers[e].append(top)
    cnf.extend(covers)
    var = {(Bv[i], Bv[j]): p for (i, j), p in bp.arc.items()}
    var.update({(Av[j], Av[i]): off + p for (i, j), p in bm.arc.items()})
    F = {}
    for a in range(5):
        for b in range(6):
            top += 1
            F[a, b] = var[a, Bv[b]] = top
    for group, d in (
        [([F[a, b] for a in range(5)], bp.deficit[b]) for b in range(6)] +
        [([F[a, b] for b in range(6)], off + bm.deficit[a]) for a in range(5)]
    ):
        interval(cnf, group, 0, 1)
        cnf.append([-d] + group)
        cnf.extend([[-p, d] for p in group])
    heavy = [(Bv[i], Av[j]) for i, j in edges]
    first = True
    with Minisat22(bootstrap_with=cnf) as solver:
        while solver.solve():
            if first:
                stats["jointly_witnessable_before_connectivity"] += 1
                first = False
            model = set(p for p in solver.get_model() if p > 0)
            rows = [0] * 12
            for u, v in heavy:
                rows[u] |= 1 << v
            for (u, v), p in var.items():
                if p in model and not (u < 5 and 5 <= v <= 10):
                    rows[u] |= 1 << v
            aa = [a for a in range(5) if off + bm.deficit[a] in model]
            bb = [Bv[b] for b in range(6) if bp.deficit[b] in model]
            assert len(aa) == len(bb) == 2
            allbad = set()
            stats["block_pairs_tested"] += 1
            for heads in (bb, bb[::-1]):
                full = rows.copy()
                for u, v in zip(aa, heads):
                    full[u] |= 1 << v
                bad = deletion_cuts(full)
                stats["F_pairings_checked"] += 1
                if not bad:
                    certificate(full)
                    return True
                allbad.update(bad)
            # Every strong completion must put an arc across each failed
            # cut. Learn that necessary clause, not a ban on the tree.
            for x, y in allbad:
                assert not any((x >> u & 1) and (y >> v & 1) for u, v in heavy)
                solver.add_clause([p for (u, v), p in var.items()
                                   if (x >> u & 1) and (y >> v & 1)])
    return False

def run():
    last = start
    for g in nx.nonisomorphic_trees(13):
        stats["uncolored_trees"] += 1
        color = nx.bipartite.color(g)
        r = [v for v in g if color[v] == 0]
        c = [v for v in g if color[v] == 1]
        if len(c) == 7:
            r, c = c, r
        if len(r) != 7:
            continue
        stats["7_by_6_trees"] += 1
        seen = set()
        for zr in r:
            for zc in c:
                if g.has_edge(zr, zc):
                    continue
                key, aut = marked_key(g, zr, zc)
                if key in seen:
                    continue
                seen.add(key)
                stats["marked_trees"] += 1
                stats["labeled_weight"] += factorial(6) * factorial(5) // aut
                rt = sorted((u for u in r if u != zr), key=lambda u: (g.degree[u], u)) + [zr]
                ct = sorted((u for u in c if u != zc), key=lambda u: (g.degree[u], u)) + [zc]
                bp = block(tuple(g.degree[u] for u in rt), False)
                bm = block(tuple(g.degree[v] for v in ct), True)
                if not bp.feasible or not bm.feasible:
                    continue
                stats["degree_feasible"] += 1
                edges = tuple((i, j) for i, u in enumerate(rt)
                              for j, v in enumerate(ct) if g.has_edge(u, v))
                ep, fp = side_forms(bp, edges, 5)
                em, fm = side_forms(bm, [(j, i) for i, j in edges], 6)
                score = (ep | em).bit_count()
                hist[score] += 1
                if score not in example:
                    example[score] = edges
                if score == 12 and joint(bp, bm, edges, fp, fm):
                    return
        if monotonic() - last > 40:
            print("progress", dict(stats), "seconds", round(monotonic()-start, 1), flush=True)
            last = monotonic()
    assert stats["uncolored_trees"] == 1301
    # Bipartite Cayley count, times the fraction avoiding the designated loop.
    assert 7 * stats["labeled_weight"] == 5 * 7**5 * 6**6
    print("EXHAUSTED", dict(stats))
    print("histogram: individually witnessable heavy edges", sorted(hist.items()))
    print("one maximum-score H, local (B+z row,A+z col)", example[max(hist)])
    print("elapsed", round(monotonic()-start, 2))

run()
```
