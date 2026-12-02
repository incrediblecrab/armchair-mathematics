```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import shutil
import networkx as nx

N = 10

def legal_masks(g, root=None):
    n = len(g)
    nb = [sum(1 << u for u in g[v]) for v in range(n)]
    full = (1 << n) - 1
    for black in range(1 << n):
        if root is not None and not (black >> root & 1):
            continue
        white = full ^ black
        free = 0
        for v, neighbors in enumerate(nb):
            same = neighbors & (black if black >> v & 1 else white)
            if same & (same - 1):
                break
            if not same:
                free |= 1 << v
        else:
            yield black, free

A = nx.complete_bipartite_graph(3, 3)
A.remove_edge(0, 3)
A.add_edges_from([(0, 6), (6, 3)])
B = nx.complete_bipartite_graph(2, 3)
for site in (3, 4):
    off = len(B)
    B.add_edges_from((u + off, v + off) for u, v in A.edges())
    B.add_edge(site, 6 + off)

for name, g, root, expected in [
    ("A", A, 6, ({1}, set())), ("B", B, 2, ({-1}, {-1}))
]:
    sc, fc = Counter(), Counter()
    for black, free in legal_masks(g, root):
        d = 2 * black.bit_count() - len(g)
        sc[d] += 1
        if free >> root & 1:
            fc[d] += 1
    assert (set(sc), set(fc)) == expected
    print("expanded gadget", name, "black-root histograms S,F:", dict(sc), dict(fc))

# Every bridgeless connected simple subcubic core is 2-connected: a cut
# vertex would need two edges into each of at least two components. An open
# ear decomposition thus generates it, including ears with no internal vertex.
levels = defaultdict(list)
buckets = defaultdict(list)

def insert(g, t):
    n = len(g)
    key = (n, t, nx.weisfeiler_lehman_graph_hash(g, iterations=4))
    if not any(nx.is_isomorphic(g, h) for h in buckets[key]):
        buckets[key].append(g)
        levels[t].append(g)

for n in range(3, N + 1):
    insert(nx.cycle_graph(n), 0)
for t in range(0, N - 1, 2):
    for g in levels[t]:
        n = len(g)
        sites = [v for v in g if g.degree(v) == 2]
        for u, v in combinations(sites, 2):
            for k in range(int(g.has_edge(u, v)), N - n + 1):
                h = g.copy()
                nx.add_path(h, [u, *range(n, n + k), v])
                insert(h, t + 2)

cores = [g for gs in levels.values() for g in gs if any(d == 2 for _, d in g.degree())]
by_n = Counter(map(len, cores))
atlas = Counter(len(g) for g in nx.graph_atlas_g()
                if len(g) >= 3 and min(dict(g.degree()).values()) == 2
                and max(dict(g.degree()).values()) <= 3 and nx.is_biconnected(g))
assert all(by_n[n] == atlas[n] for n in range(3, 8))
print("unrooted cores by order:", sorted(by_n.items()), flush=True)

rep = {}
counts = defaultdict(Counter)
by_sites = defaultdict(Counter)
sig_freq = Counter()

def decode(bits, n):
    return tuple(1 + 2 * (i - n) for i in range(2*n + 1) if bits >> i & 1)

for g in sorted(cores, key=len):
    n = len(g)
    sites = [v for v in range(n) if g.degree(v) == 2]
    cubic = sum(1 << v for v in range(n) if g.degree(v) == 3)
    t = cubic.bit_count()
    records = [(x, f, (x & cubic).bit_count() - t//2) for x, f in legal_masks(g)]
    for r in sites:
        rb = 1 << r
        records_r = [(x, f & x, f & ~x, bool(f & rb), j)
                     for x, f, j in records if x & rb]
        avail = sum(1 << v for v in sites if v != r)
        bm = avail
        while True:
            # With all sites A, D=1+sum(signs of cubic vertices).
            # Changing a site to B adds 2*sign, optionally canceled on a
            # free site. The optional shifts fill the entire step-two interval.
            sb = fb = 0
            k = bm.bit_count()
            for x, free_b, free_w, root_free, j in records_r:
                mid = n + j + 2*(bm & x).bit_count() - k
                lo = mid - (bm & free_b).bit_count()
                hi = mid + (bm & free_w).bit_count()
                assert 0 <= lo <= hi <= 2*n
                interval = ((1 << (hi-lo+1)) - 1) << lo
                sb |= interval
                if root_free:
                    fb |= interval
            sig = decode(sb, n), decode(fb, n)
            status = (1 in sig[0], -1 in sig[1])
            counts[n][status] += 1
            by_sites[len(sites)-1][status] += 1
            sig_freq[sig] += 1
            order = n + 7*(len(sites)-1-k) + 19*k
            if sig not in rep or order < rep[sig][0]:
                rep[sig] = (order, n, sorted(tuple(sorted(e)) for e in g.edges()),
                            r, [v for v in sites if bm >> v & 1])
            if not bm:
                break
            bm = (bm - 1) & avail

statuses = [(True, False), (False, True), (True, True), (False, False)]
print("columns: 1-in-S only, minus-1-in-F only, both, neither")
for n in sorted(counts):
    print("order", n, [counts[n][s] for s in statuses])
for k in sorted(by_sites):
    print("children", k, [by_sites[k][s] for s in statuses])
print("total layouts", sum(sig_freq.values()), "distinct signatures", len(rep))
bad = {s for s in rep if 1 not in s[0] and -1 not in s[1]}
print("failing signatures", len(bad), "target frequency", sig_freq[((-1,), ())])
for s in sorted(bad)[:12]:
    print("failure S,F; multiplicity; smallest (expanded order, core order, edges, root, B sites):",
          s, sig_freq[s], rep[s])

def center(a, b, c):
    triples = (a, b, c)
    d = {1-x-y-z for x,y,z in product(a[0], b[0], c[0])}
    for i in range(3):
        d.update(1+x-y-z for x,y,z in product(triples[i][1],
                 triples[(i+1)%3][0], triples[(i+2)%3][0]))
    return d | {-x for x in d}

hits = []
tested = 0
for tri in combinations_with_replacement(rep, 3):
    if not any(s in bad for s in tri):
        continue
    tested += 1
    d = center(*tri)
    if d.isdisjoint({-2, 0, 2}):
        hits.append((1 + sum(rep[s][0] for s in tri), tri, sorted(d)))
print("signature triples containing a failure:", tested, "predicted counterexamples:", len(hits))
for order, tri, spectrum in sorted(hits)[:3]:
    print("CANDIDATE", order, spectrum, [rep[s] for s in tri])
print("available larger census generator:", shutil.which("geng") or shutil.which("nauty-geng"))
```
