```python
from itertools import combinations, permutations, product
from collections import defaultdict
import numpy as np
import networkx as nx

V = range(6)
trees = {
    "path": [(0,1),(1,2),(2,3),(3,4),(4,5)],
    "arms 3,1,1": [(0,1),(1,2),(2,3),(0,4),(0,5)],
    "arms 2,2,1": [(0,1),(1,2),(0,3),(3,4),(0,5)],
    "double star": [(0,1),(0,2),(0,3),(1,4),(1,5)],
    "arms 2,1,1,1": [(0,1),(1,2),(0,3),(0,4),(0,5)],
    "star": [(0,j) for j in range(1,6)],
}
assert len({nx.to_graph6_bytes(nx.Graph(t), header=False) for t in trees.values()}) == 6
assert all(not nx.is_isomorphic(nx.Graph(s), nx.Graph(t))
           for s,t in combinations(trees.values(), 2))

def cell(i,j):
    return 1 << (6*i+j)

rect = [[sum(y << (6*i) for i in V if x >> i & 1)
         for y in range(64)] for x in range(64)]
deletions = [sum(1 << v for v in s) for n in range(4)
             for s in combinations(range(12), n)]
assert len(deletions) == 299

# Enumerate all ordered nonempty sides X,Y of every deletion.
# F lists entries that must be absent in the A matrix for neither
# internal block to cross X -> Y. H,L list the crossing cross-block cells.
cuts = set()
for s in deletions:
    live = 4095 ^ s
    x = (live-1) & live
    while x:
        y = live ^ x
        xa, xb, ya, yb = x & 63, x >> 6, y & 63, y >> 6
        if not ((xa and ya.bit_count() > 2) or (yb and xb.bit_count() > 2)):
            f = rect[xa][ya] | rect[yb][xb]
            if f.bit_count() <= 10:
                cuts.add((f, rect[xb][ya], rect[xa][yb]))
        x = (x-1) & live

def completions(active, deg):
    # Enumerate missing off-diagonal entries. Column sums are deg(T).
    # Three bits per column suffice to add all six rows without carries.
    opts = [[(sum(1 << (3*j) for j in js), sum(cell(i,j) for j in js))
             for js in combinations([j for j in V if j != i], 1+(i in active))]
            for i in V]
    target = sum(d << (3*j) for j,d in enumerate(deg))
    left = defaultdict(list)
    for (a,x),(b,y),(c,z) in product(*opts[:3]):
        left[a+b+c].append(x|y|z)
    return np.array([w|x|y|z for (a,x),(b,y),(c,z) in product(*opts[3:])
                     for w in left.get(target-a-b-c, ())], dtype=np.uint64)

def verify(edges, active, p, missing, expected):
    g = nx.DiGraph()
    g.add_nodes_from(range(12))
    rows = []
    for i in V:
        row = [j for j in V if i != j and not missing & cell(i,j)]
        rows.append(sum(1 << j for j in row))
        for j in row:
            g.add_edge(i,j)
            g.add_edge(6+j,6+i)
    g.add_edges_from((i,6+j) for i,j in zip(active,p))
    heavy = [(6+u,v) for i,j in edges for u,v in [(i,j),(j,i)]]
    g.add_edges_from(heavy)
    assert all((g.out_degree(i), g.in_degree(i)) ==
               ((4,5) if i < 6 else (5,4)) for i in g)
    survivors = [[i for i in g if not s >> i & 1] for s in deletions]
    assert all(nx.is_strongly_connected(g.subgraph(live)) for live in survivors)
    witnesses, redundant = {}, None
    for u,v in heavy:
        g.remove_edge(u,v)
        for live in survivors:
            if u in live and v in live and not nx.has_path(g.subgraph(live), u, v):
                witnesses[u,v] = sorted(set(g)-set(live))
                break
        else:
            if redundant is None:
                paths = list(nx.node_disjoint_paths(g,u,v))[:4]
                assert len(paths) == 4
                redundant = ((u,v),paths)
        g.add_edge(u,v)
    assert len(witnesses) == expected
    return dict(I=active, pi_images=p, A_row_masks=rows,
                critical_separators=witnesses, redundant_paths=redundant)

for name,edges in trees.items():
    deg = [0]*6
    orbit = {}
    for e,(i,j) in enumerate(edges):
        deg[i] += 1
        deg[j] += 1
        orbit[cell(i,j)] = orbit[cell(j,i)] = e+1
    heavy_mask = sum(orbit)
    # A crossing with two heavy arcs cannot witness either single deletion.
    queries = {(f,l,orbit.get(h & heavy_mask,0)) for f,h,l in cuts
               if (h & heavy_mask).bit_count() <= 1}
    hist = [0]*6
    valid = 0
    best, exemplar = -1, None
    for active in combinations(V,4):
        mats = completions(active,deg)
        n = len(mats)
        if not n:
            continue
        ps = [p for p in permutations(active)
              if all(p[active.index(j)] == i for i,j in zip(active,p))]
        assert len(ps) == 10
        valid += n*10
        light = [sum(cell(i,j) for i,j in zip(active,p)) for p in ps]
        universe = (1 << n)-1
        absent = [int.from_bytes(np.packbits((mats & np.uint64(1 << j)) != 0,
                                             bitorder="little").tobytes(), "little")
                  for j in range(36)]
        allowed = {0:universe}
        def covers(f):
            if f not in allowed:
                bit = f & -f
                allowed[f] = covers(f ^ bit) & absent[bit.bit_length()-1]
            return allowed[f]
        marks = [[0]*6 for _ in ps]
        pi_cache = {}
        for f,l,t in queries:
            b = covers(f)
            if not b:
                continue
            if l not in pi_cache:
                pi_cache[l] = [i for i,m in enumerate(light) if not m & l]
            for i in pi_cache[l]:
                marks[i][t] |= b
        for p,(bad,*flags) in zip(ps,marks):
            # bad: a zero-arc cut. Each flag: a cut with exactly the
            # specified single heavy arc or its converse mate as sole exit.
            # The mate has its own single-arc witness by self-converseness.
            groups = [universe ^ bad]
            for flag in flags:
                nxt = [0]*(len(groups)+1)
                for j,b in enumerate(groups):
                    nxt[j] |= b & ~flag
                    nxt[j+1] |= b & flag
                groups = nxt
            for j,b in enumerate(groups):
                hist[j] += b.bit_count()
                if b and 2*j > best:
                    best = 2*j
                    idx = (b & -b).bit_length()-1
                    exemplar = (active,p,int(mats[idx]))
    print(name, "T=", edges, "degree_valid=", valid, "strong=", sum(hist),
          "hist_for_0_2_4_6_8_10=", hist, "max=", None if best < 0 else best,
          flush=True)
    if exemplar is not None:
        print("verified maximizer (a_i=i, b_i=6+i):",
              verify(edges,*exemplar,best), flush=True)
```
