```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def canonical(a):
    # Equitable refinement followed by exhaustive individualization of one cell.
    def visit(cells):
        while True:
            new = []
            for c in cells:
                if c.bit_count() == 1:
                    new.append(c)
                    continue
                groups = {}
                for v in bits(c):
                    sig = tuple((a[v] & d).bit_count() for d in cells)
                    groups[sig] = groups.get(sig, 0) | (1 << v)
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(cells):
                break
            cells = new
        if len(cells) == len(a):
            p = [c.bit_length() - 1 for c in cells]
            return tuple(sum(1 << j for j, v in enumerate(p) if a[u] >> v & 1)
                         for u in p)
        _, i = min((c.bit_count(), i) for i, c in enumerate(cells) if c.bit_count() > 1)
        c = cells[i]
        return min(visit(cells[:i] + [1 << v, c ^ (1 << v)] + cells[i+1:])
                   for v in bits(c))
    return visit([(1 << len(a)) - 1])

def graphs(n):
    layer = set()
    for g in nx.nonisomorphic_trees(n):
        if max(dict(g.degree()).values()) <= 3:
            layer.add(canonical(tuple(sum(1 << w for w in g[v]) for v in range(n))))
    # Every connected graph is obtained from a spanning tree by adding edges.
    while layer:
        yield from sorted(layer)
        nxt = set()
        for a in layer:
            for i, j in combinations([v for v in range(n) if a[v].bit_count() < 3], 2):
                if a[i] >> j & 1 or a[i] & a[j]:
                    continue
                b = list(a)
                b[i] |= 1 << j
                b[j] |= 1 << i
                nxt.add(canonical(tuple(b)))
        layer = nxt

def independent(a):
    sets = [0]
    for v, adj in enumerate(a):
        sets += [s | (1 << v) for s in sets if not s & adj]
    return sets

def integers(x):
    vals = [F(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(t.denominator for t in vals))
    return [int(t*d) for t in vals], d

def chi(a):
    sets = independent(a)
    A = np.array([[(s >> v) & 1 for s in sets] for v in range(len(a))])
    res = linprog(np.ones(len(sets)), A_ub=-A, b_ub=-np.ones(len(a)), method="highs-ds")
    assert res.success, res.message
    x, d = integers(res.x)
    y, e = integers(-res.ineqlin.marginals)
    assert min(x) >= 0 and min(y) >= 0
    assert all(sum(w for s, w in zip(sets, x) if s >> v & 1) >= d for v in range(len(a)))
    assert max(sum(y[v] for v in bits(s)) for s in sets) <= e
    q = F(sum(x), d)
    assert q == F(sum(y), e)
    return q

def marked(a):
    T = [v for v in range(len(a)) if a[v].bit_count() == 2]
    if len(T) < 3:
        return []
    g = nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((v, w) for v in g for w in bits(a[v]) if v < w)
    if not nx.check_planarity(g)[0]:
        return []
    autos = list(nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    unseen = set(combinations(T, 3))
    out = []
    while unseen:
        t = min(unseen)
        unseen.difference_update(tuple(sorted(f[v] for v in t)) for f in autos)
        # A new vertex adjacent to the triple tests cofaciality in SOME embedding.
        h = g.copy()
        h.add_edges_from((len(a), v) for v in t)
        if nx.check_planarity(h)[0]:
            out.append(t)
    return out

by_q = defaultdict(list)
for n in range(4, 11):
    total = eligible = 0
    for a in graphs(n):
        total += 1
        ts = marked(a)
        if ts:
            eligible += 1
            by_q[chi(a)].append((a, ts))
    print("order, connected triangle-free subcubic, eligible unmarked:", n, total, eligible, flush=True)

print("exact chi_f : number of marked patch types")
for q in sorted(by_q, reverse=True):
    print(str(q), sum(len(ts) for a, ts in by_q[q]))

selected = []
for q in sorted(by_q, reverse=True):
    if q > F(8, 3):
        continue
    # Ties: diversify underlying graphs before reusing a different marking.
    rows = sorted(by_q[q], key=lambda row: (
        sum(x.bit_count() == 1 for x in row[0]),
        -sum(x.bit_count() for x in row[0]), row[0]))
    for k in range(max(len(ts) for a, ts in rows)):
        for a, ts in rows:
            if k < len(ts):
                edges = " ".join(f"{i}{j}" for i in range(len(a)) for j in bits(a[i]) if i < j)
                selected.append((str(q), len(a), edges, ts[k]))
                if len(selected) == 12:
                    break
        if len(selected) == 12:
            break
    if len(selected) == 12:
        break
assert len(selected) == 12
print("SELECTED = [")
for row in selected:
    print(repr(row) + ",")
print("]")
```
