```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

start = monotonic()
deadline = start + 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def cores():
    seen = set()
    for t in nx.nonisomorphic_trees(13):
        color = nx.bipartite.color(t)
        r = [u for u in t if color[u]]
        c = [u for u in t if not color[u]]
        if len(c) == 7:
            r, c = c, r
        if len(r) != 7:
            continue
        h0 = tuple(sum(1 << v for v in range(6) if t.has_edge(u, c[v])) for u in r)
        for i, u in enumerate(r):
            for j, v in enumerate(c):
                if h0[i] >> j & 1:
                    continue
                p = nx.shortest_path(t, u, v)
                on = set(p)
                def branch(a, parent):
                    return "(" + "".join(sorted(branch(b, a) for b in t[a]
                                                if b != parent and b not in on)) + ")"
                ring = tuple(branch(a, None) for a in p)
                key = min(s[k:] + s[:k] for s in (ring, ring[::-1])
                          for k in range(len(s)))
                if key in seen:
                    continue
                seen.add(key)
                h = list(h0)
                h[i] |= 1 << j
                cycle = []
                for a, b in zip(p, p[1:] + p[:1]):
                    if a in c:
                        a, b = b, a
                    cycle.append(6*r.index(a) + c.index(b))
                yield tuple(h), tuple(sorted(cycle))

@cache
def supply(ds, a, b):
    return sum(min(d, b + min(d-1, a)) for d in ds)

@cache
def capacity(o, inside, outside):
    # Integral bipartite flow cut inequalities, with at least one
    # ordinary neighbor at each high vertex. m,n count forbidden sinks.
    def ok(m, n):
        return all(3*a + 4*b <= supply(outside, a, b) +
                   supply(inside, max(0, a-m), max(0, b-n))
                   for a in range(3) for b in range(o+1))
    return tuple(next((n for n in range(o, -1, -1) if ok(m, n)), -1)
                 for m in range(3))

@lru_cache(1024)
def bounds(ds, o):
    exact = []
    prefix = []
    for s in range(1 << len(ds)):
        inside = tuple(sorted(ds[i] for i in bits(s)))
        outside = tuple(sorted(ds[i] for i in range(len(ds)) if not (s >> i & 1)))
        b = capacity(o, inside, outside)
        exact.append(b)
        prefix.append([max((k+b[k] for k in range(m+1) if b[k] >= 0),
                           default=-100) for m in range(3)])
    return exact, np.array(prefix, dtype=np.int16)

def subset_matrix(n):
    return ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.int16)

R, C = subset_matrix(7), subset_matrix(6)
sizes = 10 - R.sum(1)[:, None] - C.sum(1)[None, :]
indices = np.arange(42, dtype=np.int16).reshape(7, 6)

@lru_cache(2)
def rectangles(h):
    g = C[list(h)]
    i, j = np.nonzero(((R @ g @ C.T) == 1) & (sizes >= 0))
    return i, j, (R @ (g * indices) @ C.T)[i, j], sizes[i, j]

def degrees(h, ex):
    return (tuple(5-m.bit_count() for m in h),
            tuple(5+int(v == ex)-sum(m >> v & 1 for m in h) for v in range(6)))

cases = []
nc = nd = nz = 0
for h, cycle in cores():
    nc += 1
    rd, cd = degrees(h, -1)
    if min(rd) < 1 or min(cd) < 0 or cd.count(0) > 1:
        continue
    tr = bounds(rd, 4)[1]
    if tr[0, 0] < 0:
        continue
    i, j, eid, need = rectangles(h)
    edges = {6*u+v for u in range(7) for v in bits(h[u])}
    for ex in range(6):
        ds = degrees(h, ex)[1]
        if min(ds) < 1:
            continue
        tc = bounds(ds, 3)[1]
        if tc[0, 0] < 0:
            continue
        nd += 1
        limit = np.maximum.reduce([tr[i, m]+tc[j, 2-m] for m in range(3)])
        missing = edges - set(map(int, np.unique(eid[need <= limit])))
        good = tuple(e for e in cycle if missing <= {e})
        if good:
            cases.append((h, ex, good))
            nz += len(good)

print("regenerated cores, feasible head choices, survivors, markings:",
      nc, nd, len(cases), nz, "seconds", round(monotonic()-start, 1), flush=True)
assert (nc, nd, len(cases), nz) == (3313, 15363, 582, 2645)

@lru_cache(24)
def options(ds, o, low_rows):
    result = []
    for s, bound in enumerate(bounds(ds, o)[0]):
        groups = [[] for _ in range(o+3)]
        for t in range(1 << (o+2)):
            if (t >> 2).bit_count() > bound[(t & 3).bit_count()]:
                continue
            ban = (sum(s << (6*u) for u in bits(t)) if low_rows else
                   sum(t << (30+6*u) for u in bits(s)))
            groups[t.bit_count()].append((t & 3, ban))
        result.append(groups)
    return result

def exact(add, xs, n):
    xs = list(xs)
    if not 0 <= n <= len(xs):
        add([])
        return
    for ss in combinations(xs, n+1):
        add([-x for x in ss])
    for ss in combinations(xs, len(xs)-n+1):
        add(list(ss))

# Augmented rows 0..4 are low, 5..11 high; columns 0..5 high, 6..11 low.
cells = {(u, v): 1+6*u+v for u in range(5) for v in range(6)}
cells.update({(5+u, 6+v): 31+6*u+v for u in range(7) for v in range(6)})
ALL = (1 << 12)-1

def reach(rows, u, alive, omit=None):
    seen = front = 1 << u
    while front:
        nxt = 0
        for a in bits(front):
            row = rows[a]
            if omit is not None and a == omit[0]:
                row &= ~(1 << omit[1])
            nxt |= row
        front = nxt & alive & ~seen
        seen |= front
    return seen

def certificate(g, match):
    inv = {v:u for u, v in enumerate(match)}
    assert len(inv) == 12 and all(g[u] >> v & 1 for u, v in enumerate(match))
    rows = [sum(1 << inv[v] for v in bits(row) if inv[v] != u)
            for u, row in enumerate(g)]
    arcs = [(u, v) for u in range(12) for v in bits(rows[u])]
    deg = [(sum(row >> v & 1 for row in rows), rows[v].bit_count()) for v in range(12)]
    assert len(arcs) == 43 and (3, 3) not in deg
    deletions = [s for k in range(3) for s in combinations(range(12), k)]
    tests, sep = [], {}
    for ss in deletions:
        alive = ALL ^ sum(1 << a for a in ss)
        assert all(reach(rows, a, alive) == alive for a in bits(alive))
        tests.append((ss, alive))
        for e in arcs:
            a, b = e
            if e not in sep and alive >> a & 1 and alive >> b & 1:
                if not (reach(rows, a, alive, e) >> b & 1):
                    sep[e] = ss
    assert len(tests) == 79 and len(sep) == 43
    print("HIT arcs", arcs, "degrees (in,out)", deg,
          "S and common reachable mask for every surviving start", tests,
          "arc separators", sep, flush=True)

def test(h, ex, good, solver):
    add = solver.add_clause
    rd, cd = degrees(h, ex)
    left, right = options(cd, 3, True), options(rd, 4, False)
    cuts = {6*u+v:set() for u in range(7) for v in bits(h[u])}
    for i, j, e, n in zip(*(a.tolist() for a in rectangles(h))):
        acc = cuts[e]
        for a in range(max(0, n-6), min(n, 5)+1):
            for am, ax in left[j][a]:
                for bm, bx in right[i][n-a]:
                    if not am & bm:
                        acc.add(ax | bx)
    assert all(cuts[e] for z in good for e in cuts if e != z)
    for u in range(5):
        exact(add, (cells[u,v] for v in range(6)), 3+int(u >= 2))
    for v in range(6):
        exact(add, (cells[u,v] for u in range(5)), cd[v])
        add([cells[u,v] for u in range(2, 5)])
    for u in range(5, 12):
        exact(add, (cells[u,v] for v in range(6, 12)), rd[u-5])
        add([cells[u,v] for v in range(8, 12)])
    for v in range(6, 12):
        exact(add, (cells[u,v] for u in range(5, 12)), 3+int(v >= 8))

    top = 72
    def new():
        nonlocal top
        top += 1
        return top

    z = {e:new() for e in good}
    exact(add, z.values(), 1)
    split = (1 << 30)-1
    memo = {}
    def absent(m):
        if not (m & (m-1)):
            assert m
            return -m.bit_length()
        if m not in memo:
            w = memo[m] = new()
            if m & split and m >> 30:
                add([-w, absent(m & split)])
                add([-w, absent(m & ~split)])
            else:
                for a in bits(m):
                    add([-w, -1-a])
        return memo[m]
    for e, masks in cuts.items():
        if 0 not in masks:
            add(([z[e]] if e in z else []) + [absent(m) for m in sorted(masks)])

    def solve():
        solver.conf_budget(30000)
        return solver.solve_limited()
    outcome = solve()
    if outcome is not True:
        return "shared-witness UNSAT" if outcome is False else "shared-witness UNKNOWN"

    # A perfect matching containing z identifies the row and column copies
    # of each vertex. No F edge may be diagonal.
    diagonal = {(5+e//6, e%6):w for e, w in z.items()}
    for cell, x in cells.items():
        diagonal[cell] = w = new()
        add([-w, x])
    for a in range(12):
        exact(add, (w for (u,v), w in diagonal.items() if u == a), 1)
        exact(add, (w for (u,v), w in diagonal.items() if v == a), 1)
    rounds = 0
    while monotonic() < deadline:
        outcome = solve()
        if outcome is not True:
            if outcome is None:
                return "matching/expansion UNKNOWN"
            return "expansion UNSAT" if rounds else "diagonal UNSAT"
        pos = set(x for x in solver.get_model() if x > 0)
        g = [1 << 6, 1 << 7, 0, 0, 0, *h]
        for (u,v), x in cells.items():
            if x in pos:
                g[u] |= 1 << v
        # A nonempty empty rectangle of total side size >=10 violates
        # strong 3-connectivity after contracting any diagonal matching.
        unions = [0]*4096
        bad = set()
        for a in range(1, 4096):
            b = a & -a
            unions[a] = unions[a ^ b] | g[b.bit_length()-1]
            missing = ALL ^ unions[a]
            if missing and a.bit_count() + missing.bit_count() >= 10:
                bad.add(tuple(x for (u,v), x in cells.items()
                              if a >> u & 1 and missing >> v & 1))
        if not bad:
            match = dict((u,v) for (u,v), w in diagonal.items() if w in pos)
            certificate(g, [match[u] for u in range(12)])
            return "HIT"
        for clause in sorted(bad):
            add(list(clause))
        rounds += 1
    return "time limit during expansion"

counts = Counter()
unresolved = []
done = 0
for idx, case in enumerate(cases):
    if monotonic() >= deadline:
        break
    with Glucose4() as solver:
        status = test(*case, solver)
    counts[status] += 1
    done = idx+1
    if "UNSAT" not in status:
        unresolved.append((idx, case, status))
    if status == "HIT":
        break
    if done % 100 == 0:
        print(done, dict(counts), "seconds", round(monotonic()-start, 1), flush=True)
print("processed", done, "/", len(cases), "outcomes", dict(counts),
      "unresolved", unresolved, "seconds", round(monotonic()-start, 1))
```
