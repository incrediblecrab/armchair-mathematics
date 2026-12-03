```python
import itertools as it
import math
from collections import Counter, defaultdict
from functools import cache, reduce
from operator import and_, or_
import networkx as nx

def edge(u, v):
    return min(u, v), max(u, v)

def seed(t):
    g = nx.cycle_graph(5)
    for a in (0, 2, 5, 8)[:t]:
        x, y = g[a]
        b = len(g)
        c, d = b + 1, b + 2
        g.remove_node(a)
        nx.add_path(g, (a, b, c, d))
        g.add_edges_from(it.product((x, y), (a, d)))
    return g

def repairs(g, t):
    pent = set()
    def walk(p):
        if len(p) == 5:
            if g.has_edge(p[-1], p[0]):
                pent.add(frozenset(edge(p[i-1], p[i]) for i in range(5)))
            return
        for v in g[p[-1]]:
            if v > p[0] and v not in p:
                walk(p + (v,))
    for u in g:
        walk((u,))
    hits = set()
    def branch(f):
        miss = next((p for p in sorted_pent if p.isdisjoint(f)), None)
        if miss is None:
            hits.add(tuple(sorted(f)))
        elif len(f) < t + 1:
            for e in miss:
                branch(f | {e})
    sorted_pent = sorted(pent, key=lambda p: sorted(p))
    branch(set())
    assert hits and min(map(len, hits)) == t + 1
    return sorted(hits)

def faces(g):
    ok, emb = nx.check_planarity(g)
    assert ok
    seen = set()
    out = []
    for u in sorted(g):
        for v in sorted(g[u]):
            if (u, v) not in seen:
                f = tuple(emb.traverse_face(u, v, seen))
                assert len(f) == len(set(f))
                out.append(f)
    return out

def odd_girth(g):
    best = math.inf
    for u in g:
        d = nx.single_source_shortest_path_length(g, u)
        for x, y in g.edges:
            if (d[x] - d[y]) % 2 == 0:
                best = min(best, d[x] + d[y] + 1)
    return best

def maximum_sets(g):
    adj = [sum(1 << v for v in g[u]) for u in range(len(g))]
    @cache
    def a(m):
        if not m:
            return 0
        b = m & -m
        r = m ^ b
        return max(a(r), 1 + a(r & ~adj[b.bit_length()-1]))
    def gen(m, s):
        if not m:
            yield s
            return
        b = m & -m
        r = m ^ b
        q = r & ~adj[b.bit_length()-1]
        if a(r) == a(m):
            yield from gen(r, s)
        if 1 + a(q) == a(m):
            yield from gen(q, s | b)
    full = (1 << len(g)) - 1
    ans = a(full), list(gen(full, 0))
    a.cache_clear()
    return ans

blocks = []
for t in range(1, 5):
    base = seed(t)
    fs = faces(base)
    stats = []
    for F in repairs(base, t):
        g = base.copy()
        added = {}
        for u, v in F:
            x = len(g)
            g.remove_edge(u, v)
            nx.add_path(g, (u, x, x+1, v))
            added[u, v], added[v, u] = (x, x+1), (x+1, x)
        boundaries = [tuple(x for i, u in enumerate(f)
                            for x in (u,) + added.get((u, f[(i+1) % len(f)]), ()))
                      for f in fs]
        alpha, maxima = maximum_sets(g)
        assert odd_girth(g) == 7 and 2*len(g) - 5*alpha == -1
        tables = []
        for f in boundaries:
            tab = defaultdict(int)
            for i, m in enumerate(maxima):
                p = sum(((m >> v) & 1) << j for j, v in enumerate(f))
                tab[p] |= 1 << i
            tables.append(dict(tab))
        blocks.append((t, F, g, boundaries, alpha, tables))
        stats.append(len(maxima))
    print("t, order, alpha, labeled minimum repairs, range of #maximum sets:",
          t, len(g), alpha, len(stats), (min(stats), max(stats)), flush=True)

known = ((0,13), (2,16), (3,4), (5,6), (8,9))
assert any(t == 4 and F == known for t,F,*_ in blocks)

# Library of oriented leaf faces. Merge identical signature relations only for
# compatibility tests; retain multiplicities for counting the labeled gluings.
library = defaultdict(dict)
orientation_count = Counter()
for bi, (_, _, _, fs, _, tabs) in enumerate(blocks):
    for fi, (f, tab) in enumerate(zip(fs, tabs)):
        d = len(f)
        for sign, shift in it.product((1, -1), range(d)):
            perm = [(shift + j*sign) % d for j in range(d)]
            rel = frozenset(sum(((p >> i) & 1) << j for j, i in enumerate(perm))
                            for p in tab)
            library[d].setdefault(rel, (bi, fi, sign, shift))
            orientation_count[d] += 1
print("length: (oriented faces, distinct relations, universal signatures)",
      {d: (orientation_count[d], len(rs), len(frozenset.intersection(*rs)))
       for d, rs in sorted(library.items())}, flush=True)

def check_empty(center, attachments):
    t,F,g,fs,alpha,_ = blocks[center]
    q = g.copy()
    w = [1]*len(q)
    desc = []
    upper = alpha
    for cf,(bi,fi,sign,shift) in attachments:
        lt,lf,h,hs,la,_ = blocks[bi]
        upper += la
        a,b = fs[cf], hs[fi]
        mp = {b[(shift+sign*j) % len(b)]: u for j,u in enumerate(a)}
        desc.append((lt,lf,tuple((v,mp[v]) for v in sorted(mp))))
        for u in h:
            if u in mp:
                w[mp[u]] += 1
            else:
                mp[u] = len(w)
                w.append(1)
        q.add_edges_from((mp[u],mp[v]) for u,v in h.edges)
    assert nx.number_of_selfloops(q) == 0
    og = odd_girth(q)
    planar = nx.check_planarity(q)[0]
    if not planar or og < 7:
        return ("inadmissible", planar, og)
    adj = [sum(1 << v for v in q[u]) for u in range(len(q))]
    @cache
    def mw(m):
        if not m:
            return 0
        bits = [i for i in range(len(q)) if m >> i & 1]
        u = max(bits, key=lambda i: (adj[i] & m).bit_count())
        r = m ^ (1 << u)
        return max(mw(r), w[u] + mw(r & ~adj[u]))
    M = mw((1 << len(q))-1)
    W = sum(w)
    assert M < upper and 2*W > 5*M
    print("COUNTEREXAMPLE center (t,F), leaves (t,F,leaf->center pairs):",
          (t,F), desc, flush=True)
    print("simple quotient edges, weights in vertex order, planar, odd girth, W, M, 2W-5M:",
          sorted(edge(u,v) for u,v in q.edges), w, planar, og, W, M, 2*W-5*M, flush=True)
    return ("certificate", W, M)

# A single central maximum must satisfy *all* leaves. Minimize each face's
# family of allowed-central-maximum masks by inclusion: a disjoint tuple
# exists iff one exists among the inclusion-minimal masks.
total = Counter()
proved = Counter()
unresolved = Counter()
diagnostics = Counter()
for ci, (_, _, g, fs, alpha, tabs) in enumerate(blocks):
    opts, universal = [], []
    for f, tab in zip(fs, tabs):
        masks = {}
        for rel, rep in library[len(f)].items():
            m = reduce(or_, (tab.get(p, 0) for p in rel), 0)
            masks.setdefault(m, rep)
        minimal = []
        for m in sorted(masks, key=int.bit_count):
            if not any((old & m) == old for old, _ in minimal):
                minimal.append((m, masks[m]))
        opts.append(minimal)
        universal.append(reduce(and_, masks))
    for h in (2, 3, 4):
        for D in it.combinations(range(len(fs)), h-1):
            count = math.prod(orientation_count[len(fs[j])] for j in D)
            total[h] += count
            if reduce(and_, (universal[j] for j in D)):
                proved[h] += count
                continue
            bad = next((choices for choices in it.product(*(opts[j] for j in D))
                        if not reduce(and_, (m for m, rep in choices))), None)
            if bad is None:
                proved[h] += count
            else:
                unresolved[h] += 1
                result = check_empty(ci, [(j, rep) for j, (m, rep) in zip(D, bad)])
                diagnostics[result] += 1
                if result[0] == "certificate":
                    raise SystemExit
print("rooted full-face stars, before odd-girth filtering; h: "
      "(labeled orientations, orientations in fully compatible face-subsets, "
      "center/face-subsets with at least one empty match)",
      {h:(total[h], proved[h], unresolved[h]) for h in (2,3,4)})
print("first empty representative per incompatible center/face-subset:", dict(diagnostics))
```
