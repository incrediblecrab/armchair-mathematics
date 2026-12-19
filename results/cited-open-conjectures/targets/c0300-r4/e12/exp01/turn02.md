```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
from shutil import which
from importlib.util import find_spec
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def indep(a):
    out = [0]
    for v, row in enumerate(a):
        out += [s | (1 << v) for s in out if not (row & s)]
    return out

def extend(gs):
    bins = defaultdict(list)
    for g in gs:
        n = len(g)
        ports = [v for v in g if g.degree(v) < 3]
        for d in range(4):
            for nbr in combinations(ports, d):
                if any(g.has_edge(x,y) for x,y in combinations(nbr,2)):
                    continue
                if any(g.degree(v) + (v in nbr) < d for v in g):
                    continue
                h = g.copy()
                h.add_node(n)
                h.add_edges_from((n,v) for v in nbr)
                key = nx.weisfeiler_lehman_graph_hash(h)
                if not any(nx.is_isomorphic(h,p) for p in bins[key]):
                    bins[key].append(h)
    return [g for bucket in bins.values() for g in bucket]

def patterns():
    gs = [g for g in nx.graph_atlas_g() if len(g)==7
          and max(dict(g.degree()).values()) <= 3 and not any(nx.triangles(g).values())]
    for g in extend(extend(gs)):
        a = tuple(sum(1 << u for u in g[v]) for v in range(9))
        ii = indep(a)
        if max(map(int.bit_count,ii)) != 4 or not nx.check_planarity(g)[0]:
            continue
        def passes(s):
            closed = s
            free = 0
            for v in bits(s):
                closed |= a[v]
                free += 3-a[v].bit_count()
            t = s.bit_count()
            return 3*(32-closed.bit_count()-free) <= 8*(12-t-(t>=4))
        if all(map(passes,ii)):
            yield a

@lru_cache(maxsize=4096)
def choices(cols, v, adj, cap):
    # A column is the mask of marked neighbors of one outside vertex.
    # Equal columns are interchangeable; new neighbors start fresh columns.
    b = 1 << v
    groups = sorted(Counter(cols).items())
    out = []
    def visit(i, left, prefix):
        if i == len(groups):
            for fresh in range(left+1):
                out.append(tuple(sorted(prefix + [b]*fresh)))
            return
        c, mult = groups[i]
        upper = 0 if c.bit_count()==3 or c & adj else min(mult,left)
        for j in range(upper+1):
            visit(i+1,left-j,prefix+[c]*(mult-j)+[c|b]*j)
    visit(0,cap,[])
    return tuple(out)

def census(a, deadline):
    ii = indep(a)
    caps = tuple(3-r.bit_count() for r in a)
    four = [s for s in ii if s.bit_count()==4]
    # Choose the maximum Q forcing the largest residual core. One Q per
    # induced pattern suffices: every obstruction must pass for that Q.
    q = min(four,key=lambda s: (sum(caps[v] for v in bits(s)),s))
    order = sorted(range(9),key=lambda v:(not bool(q & (1<<v)),-caps[v],v))
    closed = {}
    for s in ii:
        z = s
        for v in bits(s):
            z |= a[v]
        closed[s] = z
    capsum = [sum(caps[v] for v in bits(s)) for s in range(512)]
    byh = Counter()
    leaves = visits = 0

    def rec(i, done, cols):
        nonlocal leaves, visits
        visits += 1
        if not (visits & 1023) and monotonic() >= deadline:
            raise TimeoutError
        # Exact present columns, optimistic distinct fresh neighbors for marks
        # not yet processed. Every independent four-set dominates the nine marks.
        if any(sum(bool(c&s) for c in cols) + capsum[s & ~done] < 5 for s in four):
            return
        if i != 9:
            v = order[i]
            for cc in choices(cols,v,a[v],caps[v]):
                rec(i+1,done | (1<<v),cc)
            return
        leaves += 1
        # All edges meeting a mark are now specified. No exterior-exterior
        # edges have been fixed. Ports with a common marked neighbor are
        # necessarily pairwise nonadjacent by triangle-freeness.
        h = 23 - sum(bool(c&q) for c in cols)
        byh[h,"mark-screen"] += 1
        ext = {}
        for s in ii:
            ext[s] = sum(1<<j for j,c in enumerate(cols) if c&s)
        forced = {(j,) for j in range(len(cols))}
        for v in range(9):
            ports = tuple(bits(ext[1<<v]))
            for d in range(2,len(ports)+1):
                forced.update(combinations(ports,d))
        for pp in sorted(forced,key=lambda p:(-len(p),p)):
            pmark = pmask = spare = 0
            for j in pp:
                pmark |= cols[j]
                pmask |= 1<<j
                spare += 3-cols[j].bit_count()
            for s in ii:
                if s & pmark:
                    continue
                t = len(pp)+s.bit_count()
                # Upper bound on closed neighborhood of this forced independent
                # set; all as-yet unknown neighbors of its ports are exterior.
                ub = (closed[s]|pmark).bit_count() + min(
                    23,(ext[s]|pmask).bit_count()+spare)
                if 3*(32-ub) > 8*(12-t-(s.bit_count()>=4)):
                    return
        byh[h,"port-screen"] += 1
        # Planarity here is necessary even before any exterior edges are added.
        b = nx.Graph()
        b.add_nodes_from(range(9+len(cols)))
        b.add_edges_from((v,u) for v in range(9) for u in bits(a[v]) if u<v)
        b.add_edges_from((9+j,v) for j,c in enumerate(cols) for v in bits(c))
        if nx.check_planarity(b)[0]:
            byh[h,"planar-shell"] += 1

    complete = True
    try:
        rec(0,0,())
    except TimeoutError:
        complete = False
    return tuple(bits(q)), tuple(caps), complete, visits, leaves, sorted(byh.items())

aa = sorted(patterns())
assert len(aa)==4
for a in aa:
    print("S adjacency masks",a,flush=True)
    print("Q, free slots, complete, nodes, full incidences, counts:",
          census(a,monotonic()+53),flush=True)
    choices.cache_clear()
print("Core enumeration support:",
      {p:bool(find_spec(p)) for p in ("igraph","pynauty","sage","numba")},
      {p:which(p) for p in ("c++","gcc","geng","plantri")})
```
