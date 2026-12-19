```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
from math import comb
import networkx as nx

# Identify the surviving orbital graph without assuming it is the benchmark.
D = (18, 18, 12, 12)
X = (7, 1, 1, 16, 16, 13)
def neg(mask, p):
    return sum(1 << ((-i) % p) for i in range(p) if mask >> i & 1)

m = [[0]*4 for _ in range(4)]
for i in range(4):
    m[i][i] = D[i]
for (i,j), x in zip(combinations(range(4),2), X):
    m[i][j], m[j][i] = x, neg(x,5)

G = nx.Graph()
G.add_nodes_from(range(20))
for u,v in combinations(range(20),2):
    if not (m[u//5][v//5] >> ((v-u) % 5) & 1):
        G.add_edge(u,v)

twins = {}
for v in G:
    twins.setdefault(frozenset(G[v]), []).append(v)
fibers = sorted(twins.values())
assert len(fibers) == 10 and all(len(f) == 2 for f in fibers)
Q = nx.Graph()
Q.add_nodes_from(range(10))
Q.add_edges_from((i,j) for i,j in combinations(range(10),2)
                 if G.has_edge(fibers[i][0],fibers[j][0]))
stars = sorted(tuple(sorted(c)) for c in nx.find_cliques(Q) if len(c)==4)
labels = [tuple(i for i,s in enumerate(stars) if j in s) for j in Q]
pairs = list(combinations(range(5),2))
assert sorted(labels) == pairs
rel = {v:2*pairs.index(labels[j])+b
       for j,f in enumerate(fibers) for b,v in enumerate(f)}
def adjacent(i,j):
    return i//2 != j//2 and bool(set(pairs[i//2]) & set(pairs[j//2]))
assert all(G.has_edge(i,j) == adjacent(rel[i],rel[j])
           for i,j in combinations(range(20),2))
print("Explicit survivor-to-T(5)[two twins] relabeling:",
      [rel[v] for v in range(20)], flush=True)

# Exact orbit-weighted closure and deletion tests in the benchmark labeling.
A = [sum(1 << j for j in range(20) if adjacent(i,j)) for i in range(20)]
@cache
def pm(s):
    if not s:
        return 1
    x = s & -s
    rest = s ^ x
    nb = rest & A[x.bit_length()-1]
    total = 0
    while nb:
        y = nb & -nb
        total += pm(rest ^ y)
        nb ^= y
    return total

perms = [tuple(pairs.index(tuple(sorted((g[i],g[j])))) for i,j in pairs)
         for g in permutations(range(5))]
root_perms = [g for g in perms if {g[0],g[1]} == {0,1}]
assert len(perms)==120 and len(root_perms)==4
full = (1 << 20)-1
edge = 5  # bits for vertices 0 and 2, the first twin of fibers 0 and 1
for rooted in (False, True):
    seen = set()
    orbits = sets = unmatchable = failures = hits = 0
    min_before = min_after = 10**9
    min_weight = 0
    for occ in product(range(3), repeat=10):
        if sum(occ)!=10 or occ in seen or (rooted and min(occ[:2])==0):
            continue
        orb = {tuple(occ[i] for i in g) for g in (root_perms if rooted else perms)}
        assert not (seen & orb)
        seen.update(orb)
        weight = len(orb) << (occ[2:] if rooted else occ).count(1)
        s = sum(((1 << a)-1) << (2*i) for i,a in enumerate(occ))
        inside, outside = pm(s), pm(full ^ s)
        orbits += 1
        sets += weight
        unmatchable += weight * (inside==0)
        failures += weight * (outside>0 and inside==0)
        min_before = min(min_before, inside)
        if rooted:
            after = inside-pm(s ^ edge)
            hits += weight * (outside>0 and inside>0 and after==0)
            if after < min_after:
                min_after, min_weight = after, 0
            if after == min_after:
                min_weight += weight
    assert sets == (comb(18,8) if rooted else comb(20,10))
    print("rooted" if rooted else "unrooted",
          dict(orbits=orbits, labeled_sets=sets, unmatchable=unmatchable,
               closure_failures=failures, min_p=min_before),
          (dict(witnesses=hits, min_after=min_after, sets_at_min=min_weight)
           if rooted else ""), flush=True)

# Independent larger-order check: no mask normalization or layer exchange.
# Generate all ordered two-layer regular complements of degree <=7,
# even allowing zero cross valency, and count the uniform-positive-mu filter.
for p in (11,13):
    allp = (1 << p)-1
    def rots(x):
        return [((x << j) | (x >> (p-j))) & allp for j in range(p)]
    ds = [[sum((1<<i) | (1<<(p-i)) for i in J)
           for J in combinations(range(1,(p+1)//2), t)] for t in range(4)]
    generated = [0]*8
    uniform = [0]*8
    vertex_profile = [0]*8
    for x in range(1<<p):
        w = x.bit_count()
        if w>7:
            continue
        y = neg(x,p)
        rx, ry = rots(x), rots(y)
        for t in range((7-w)//2+1):
            d = w+2*t
            for a,b in product(ds[t], repeat=2):
                generated[d] += 1
                ra, rb = rots(a), rots(b)
                # Neighborhood-intersection counts from vertex zero of
                # each layer. Simultaneous rotation covers all other roots.
                z00 = [(a&ra[j]).bit_count()+(x&rx[j]).bit_count() for j in range(p)]
                z11 = [(b&rb[j]).bit_count()+(y&ry[j]).bit_count() for j in range(p)]
                z01 = [(a&ry[j]).bit_count()+(x&rb[j]).bit_count() for j in range(p)]
                mu = ({z00[j] for j in range(1,p) if not a>>j&1} |
                      {z11[j] for j in range(1,p) if not b>>j&1} |
                      {z01[j] for j in range(p) if not x>>j&1})
                if len(mu)!=1 or 0 in mu:
                    continue
                uniform[d] += 1
                # Cross-neighbor contributions are the same multiset on
                # both layers by reversing the difference j.
                if sorted(z00[j] for j in range(p) if a>>j&1) == \
                   sorted(z11[j] for j in range(p) if b>>j&1):
                    vertex_profile[d] += 1
    print("n",2*p,"ordered raw masks",sum(generated),"by H-degree",generated,
          "uniform positive mu",uniform,"also vertex profile",vertex_profile,flush=True)
```
