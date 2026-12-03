```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

seed = (164,305,168,338,329,196,148,38,11)
control = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)

def mask(vertices):
    return sum(1 << v for v in vertices)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def arcs(rows):
    return [(u,v) for u,row in enumerate(rows) for v in bits(row)]

def transpose(rows):
    return tuple(mask(u for u,row in enumerate(rows) if row >> v & 1)
                 for v in range(len(rows)))

def reach(rows, u, allowed):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def check_base(rows, k):
    n = len(rows)
    full = (1 << n) - 1
    rev = transpose(rows)
    checked = 0
    for d in range(k):
        for S in combinations(range(n), d):
            left = full ^ mask(S)
            u = next(bits(left))
            assert reach(rows,u,left) == reach(rev,u,left) == left, (k,S)
            checked += 1
    print("base", (k,n), "strong deletions", checked, "arcs", len(arcs(rows)),
          "vertices of both degrees k",
          [v for v in range(n) if rows[v].bit_count() == rev[v].bit_count() == k])

check_base(seed, 3)
check_base(control, 4)

# Enumerate every oriented cut, not just cuts with a singleton side.
E = arcs(seed)
cuts = {e: [] for e in E}
cut_hist = Counter()
for d in range(3):
    for S in combinations(range(9), d):
        left = 511 ^ mask(S)
        X = (left-1) & left
        while X:
            Y = left ^ X
            crossing = [(u,v) for u in bits(X) for v in bits(seed[u] & Y)]
            assert crossing
            if len(crossing) == 1:
                cut_hist[d] += 1
                assert d == 2, (crossing,S)
                cuts[crossing[0]].append((X,Y))
            X = (X-1) & left

ports = list(map(mask, combinations(range(9), 3)))
need = mask((0,6,8))
eligible = []
passing_seed = []
seed_hist = Counter()
closest_seed = None
pass_without_cover = 0
for T,H in product(ports, repeat=2):
    missing = tuple(e for e in E if not any(
        not (T & X) or not (H & Y) for X,Y in cuts[e]))
    pass_without_cover += not missing
    if need & ~(T | H):
        continue
    eligible.append((T,H))
    seed_hist[len(missing)] += 1
    if not missing:
        passing_seed.append((T,H))
    record = (len(missing), tuple(bits(T)), tuple(bits(H)), missing)
    if closest_seed is None or record < closest_seed:
        closest_seed = record

print("seed sole crossings by deletion size", sorted(cut_hist.items()))
print("seed all pairs, passing before coverage, covering pairs, passing after coverage:",
      len(ports)**2, pass_without_cover, len(eligible), len(passing_seed))
print("seed covering pairs by number of unwitnessed arcs", sorted(seed_hist.items()))
print("seed closest (#missing,T,H,missing arcs)", closest_seed)
print("seed passing (exit mask,entrance mask), first 100:", passing_seed[:100])

# In the modified copy minus e=(u,v), try all triples avoiding u,v.
# A smaller separating set could be padded to such a triple. Thus absence
# of a separator is exactly the four-disjoint-bypass test by Menger.
rev = transpose(control)
heavy = [(u,v) for u,v in arcs(control)
         if control[u].bit_count() > 4 and rev[v].bit_count() > 4]
removals = [M for M in combinations(heavy,4)
            if len({u for u,v in M}) == len({v for u,v in M}) == 4]
assert len(removals) == 210, (heavy,len(removals))
allowed = {e: [16383 ^ mask(S) for S in combinations(
    [w for w in range(14) if w not in e], 3)] for e in heavy}
passing_control = []
control_hist = Counter()
closest_control = None
for M in removals:
    rows = list(control)
    for u,v in M:
        rows[u] ^= 1 << v
    bad = []
    for u,v in heavy:
        if (u,v) in M:
            continue
        rows[u] ^= 1 << v
        if all(reach(rows,u,L) & (1 << v) for L in allowed[u,v]):
            bad.append((u,v))
        rows[u] ^= 1 << v
    control_hist[len(bad)] += 1
    if not bad:
        passing_control.append(M)
    record = (len(bad), M, tuple(bad))
    if closest_control is None or record < closest_control:
        closest_control = record

print("control heavy arcs", heavy)
print("control removals, passing necessary test:", len(removals),len(passing_control))
print("control removals by number of four-bypass arcs",sorted(control_hist.items()))
print("control closest (#four-bypass arcs, removal, offending arcs)",closest_control)
print("control passing removals, first 100:",passing_control[:100])
if closest_control[0]:
    _, M, bad = closest_control
    u,v = bad[0]
    G = nx.DiGraph()
    G.add_nodes_from(range(14))
    G.add_edges_from(e for e in arcs(control) if e not in M and e != (u,v))
    paths = list(nx.node_disjoint_paths(G,u,v,cutoff=4))
    interiors = [w for p in paths for w in p[1:-1]]
    assert len(paths) == 4 and len(interiors) == len(set(interiors))
    assert all(p[0] == u and p[-1] == v and len(p) >= 3
               and all(G.has_edge(a,b) for a,b in zip(p,p[1:])) for p in paths)
    print("control closest example, verified bypasses of", (u,v), ":",paths)
```
