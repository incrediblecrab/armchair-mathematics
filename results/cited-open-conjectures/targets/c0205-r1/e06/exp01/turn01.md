```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
import hashlib
import networkx as nx
import numpy as np

# X = 0..6, Y = 7..13. A heavy forest is recorded by its seven Y->X row masks.
P = np.array([i.bit_count() for i in range(128)], dtype=int)
I = np.arange(128)
FULL = (1 << 14) - 1
GRID = np.arange(FULL + 1)
M4 = [m for m in range(128) if P[m] == 4]
DEMAND = np.array([4 * P - P[I & m] for m in M4])

def forests():
    types = {}
    for n in range(1, 8):
        for t in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            leaves = sum(d == 1 for _, d in t.degree())
            if n - 1 + leaves > 8:
                continue
            colors = nx.single_source_shortest_path_length(t, 0)
            for flip in range(2):
                c = {v: (colors[v] + flip) % 2 for v in t}
                def rooted(v, p):
                    return c[v], tuple(sorted(rooted(w, v) for w in t[v] if w != p))
                key = n, min(rooted(v, None) for v in t)
                if key not in types:
                    g = t.copy()
                    nx.set_node_attributes(g, c, "c")
                    types[key] = g
    for keys in combinations_with_replacement(sorted(types), 3):
        if sum(k[0] for k in keys) != 14:
            continue
        g = nx.disjoint_union_all([types[k] for k in keys])
        parts = [sorted((v for v in g if g.nodes[v]["c"] == c),
                        key=lambda v: (g.degree(v), v)) for c in range(2)]
        if len(parts[0]) != 7:
            continue
        g = nx.relabel_nodes(g, {v: i for i, v in enumerate(parts[0] + parts[1])})
        yield g, tuple(sum(1 << x for x in g[y]) for y in range(7, 14))

# Fixing H and orbiting the four-matching under Aut(H) gives exactly the
# same pair-orbits as fixing the four-matching and orbiting H under its stabilizer.
MATCHINGS = [tuple(7*x+y for x, y in zip(xs, ys))
             for xs in combinations(range(7), 4) for ys in permutations(range(7), 4)]

def matching_reps(g):
    autos = nx.algorithms.isomorphism.GraphMatcher(
        g, g, node_match=lambda a, b: a["c"] == b["c"]).isomorphisms_iter()
    perms = [tuple(7*p[x]+p[7+y]-7 for x in range(7) for y in range(7))
             for p in autos]
    seen = set()
    for m in MATCHINGS:
        if m not in seen:
            a, b, c, d = m
            seen.update(tuple(sorted((p[a], p[b], p[c], p[d]))) for p in perms)
            yield m
    assert len(seen) == 29400

@lru_cache(None)
def side_table(deg):
    # For X use its internal matrix; for Y use the transpose of its internal
    # matrix. Both then have rows 4-1_matched and columns 5-heavy_degree.
    # A x B is the forbidden rectangle. B contains the heavy endpoint.
    cols = np.array([5-d for d in deg])
    groups = [[] for _ in range(4)]
    for B in range(1, 128):
        rem = 127 ^ B
        A = rem
        while True:
            s = 7 - int(P[A] + P[B])
            if s <= 3 and (not A or P[B] <= 3):
                avail = np.array([(127 ^ (1 << j)) & (127 ^ A if B >> j & 1 else 127)
                                  for j in range(7)])
                # Exact integral flow criterion over every subset T of rows:
                # demand(T) <= sum_j min(column_j, number of allowed T->j).
                capacities = np.minimum(P[I[:, None] & avail], cols).sum(axis=1)
                ok = np.flatnonzero(np.all(DEMAND <= capacities, axis=1))
                if len(ok):
                    contact = min(int(P[A & M4[i]]) for i in ok)
                    groups[s].append((A, B, contact))
            if A == 0:
                break
            A = (A-1) & rem
    return tuple(np.array(group, dtype=int).reshape(-1, 3) for group in groups)

def domains(g, H, edges):
    who = np.full((128, 128), -1, dtype=int)
    lo, hi = [], []
    for e, (y, x) in enumerate(edges):
        crosses = ((I[:, None] & (1 << x)) != 0) & ((I[None, :] & (1 << (y-7))) != 0)
        who[crosses] = np.where(who[crosses] == -1, e, -2)
        # Each internal edge spends 9 units. Each vertex holds 8 (only 7
        # at a leaf). Sum separately on the two trees obtained by removing e.
        t = g.copy()
        t.remove_edge(y, x)
        a = nx.node_connected_component(t, y)
        b = nx.node_connected_component(t, x)
        lo.append(1 + len(b) + sum(g.degree(v) == 1 for v in b))
        hi.append(10 - len(a) - sum(g.degree(v) == 1 for v in a))
    lo, hi = np.array(lo), np.array(hi)
    X = side_table(tuple(g.degree(i) for i in range(7)))
    Y = side_table(tuple(g.degree(i) for i in range(7, 14)))
    out = [[] for e in edges]
    for s in range(4):
        U, V = X[s], Y[3-s]
        if not len(U) or not len(V):
            continue
        ax, bx, cx = U.T
        ay, by, cy = V.T
        ids = who[bx[:, None], by[None, :]]
        right = P[bx, None] + P[ay][None, :]
        # There is a bijection of four matched endpoints avoiding ax -> ay
        # iff the numbers of matched endpoints in ax and ay sum to at most 4.
        ok = ((ids >= 0) & (right >= lo[ids]) & (right <= hi[ids]) &
              (cx[:, None] + cy[None, :] <= 4))
        for e in range(len(edges)):
            i, j = np.nonzero(ok & (ids == e))
            if len(i):
                out[e].append(np.column_stack((ax[i] | (by[j] << 7),
                                                bx[i] | (ay[j] << 7))))
    return [np.concatenate(d) if d else np.empty((0, 2), dtype=int) for d in out]

def can_pack(options):
    # good[F] iff one footprint per child can be packed disjointly in F.
    if not options:
        return np.ones(FULL + 1, dtype=bool)
    options.sort(key=len, reverse=True)
    good = np.zeros(FULL + 1, dtype=bool)
    good[options[0]] = True
    for j in range(14):
        b = 1 << j
        a = good.reshape(-1, 2*b)
        a[:, b:] |= a[:, :b]
    for opts in options[1:]:
        nxt = np.zeros_like(good)
        for m in opts:
            ix = np.flatnonzero((GRID & m) == 0)
            nxt[ix | m] |= good[ix]
        good = nxt
    return good

def tree_support(g, edges, dom):
    # Lemma 2.1 requires disjoint L at a common head, disjoint R at a common
    # tail. Tree message passing tests these constraints jointly and exactly.
    ix = {frozenset(e): i for i, e in enumerate(edges)}
    def solve(v, p):
        kids = [solve(w, v) for w in g[v] if w != p]
        if any(not len(a) for a in kids):
            return False if p is None else np.empty(0, dtype=int)
        good = can_pack(kids)
        if p is None:
            return bool(good[FULL])
        cuts = dom[ix[frozenset((v, p))]]
        local = int(v >= 7)
        keep = good[FULL ^ cuts[:, local]]
        return np.unique(cuts[keep, 1-local])
    return all(solve(min(cc, key=lambda v: (g.degree(v), v)), None)
               for cc in nx.connected_components(g))

counts = Counter()
survivors = []
manifest = hashlib.sha256()
for g, H in forests():
    norb = sum(1 for _ in matching_reps(g))
    edges = [(7+y, x) for y, row in enumerate(H) for x in range(7) if row >> x & 1]
    assert len(edges) == 11 and nx.number_connected_components(g) == 3
    if len(nx.algorithms.bipartite.maximum_matching(g, top_nodes=range(7))) < 8:
        reason = "heavy matching below four"
    else:
        ds = domains(g, H, edges)
        if any(not len(d) for d in ds):
            reason = "an edge has no cut"
        elif not tree_support(g, edges, ds):
            reason = "incident cuts cannot be disjoint"
        else:
            reason = "survives local tests"
            survivors.append((H, norb, tuple(map(len, ds))))
    counts[reason, "forests"] += 1
    counts[reason, "pair-orbits"] += norb
    manifest.update(f"{H}|{norb}|{reason}\n".encode())
print("Counts after the component bound m+leaves <= 8 (isolates included):")
for key, value in sorted(counts.items()):
    print(key, value)
print("Forest/orbit/outcome manifest SHA256:", manifest.hexdigest())
print("Survivors: (seven heavy row masks, matching orbits, local cut counts)")
for rec in survivors:
    print(rec)
```
