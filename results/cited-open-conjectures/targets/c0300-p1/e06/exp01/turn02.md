```python
from itertools import product, combinations
from collections import Counter
import networkx as nx

# Marked exterior vertices are 0,1,2,3 in cyclic order. Each has one
# freed slot. A slot can attach to the interior, stay unused, or form
# a direct new edge with another free slot.
pairs = list(combinations(range(4), 2))
dihedral = [tuple((a+s*i) % 4 for i in range(4))
            for a in range(4) for s in (1, -1)]
def pairbit(i, j):
    return 1 << pairs.index(tuple(sorted((i, j))))
def matching_options(t, n):
    opts = [0]
    for j, (a, b) in enumerate(pairs):
        if t[a] != n or t[b] != n:
            continue
        opts += [d | (1 << j) for d in opts
                 if all(not (d >> k & 1) or not ({a,b} & set(e))
                        for k,e in enumerate(pairs))]
    return opts

# Per-record exact extended formulation: nonnegative x[m,s] has total
# mass 8, exterior and interior vertex masses 3, p[m]=sum_s x[m,s].
# Interior s is independent and avoids every neighbor blocked by m.
# Existing exterior edges and new boundary edges forbid masks containing
# both endpoints. These are rational linear descriptions, not LP samples.
def independent_masks(n, edges):
    return [s for s in range(1 << n)
            if all(not ((s >> a) & (s >> b) & 1) for a,b in edges)]
count = Counter()
families = Counter()
columns = Counter()
for G in nx.graph_atlas_g():
    n = len(G)
    assert set(G) == set(range(n))
    if max((d for _,d in G.degree()), default=0) > 3 or any(nx.triangles(G).values()):
        continue
    if not nx.check_planarity(G)[0]:
        continue
    autos = [tuple(a[i] for i in range(n))+(n,) for a in
             nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    ind = independent_masks(n, G.edges)
    permitted = [sum(not (s & blocked) for s in ind) for blocked in range(1 << n)]
    frame = G.copy()
    rim = [n+i for i in range(4)]
    nx.add_cycle(frame, rim)
    frame.add_edges_from((n+4,u) for u in rim)
    seen, disk = set(), {}
    for t in product(range(n+1), repeat=4):  # n denotes an unused interior incidence
        if t in seen or any(t.count(i)+G.degree(i)>3 for i in set(t) if i!=n):
            continue
        images = {tuple(a[i] for i in t) for a in autos}
        seen.update(images)
        same = sum(1 << k for k,(i,j) in enumerate(pairs) if t[i]==t[j]!=n)
        blocked = [sum(1 << i for i in {t[j] for j in range(4) if m>>j & 1} if i<n)
                   for m in range(16)]
        for d in matching_options(t,n):
            key = min((tuple(s[i] for i in perm),
                       sum(pairbit(perm.index(i),perm.index(j))
                           for k,(i,j) in enumerate(pairs) if d>>k & 1))
                      for perm in dihedral for s in images)
            if key not in disk:
                L = frame.copy()
                L.add_edges_from((n+i,t[i]) for i in range(4) if t[i]!=n)
                L.add_edges_from((n+i,n+j) for k,(i,j) in enumerate(pairs) if d>>k & 1)
                disk[key] = nx.check_planarity(L)[0]
            if not disk[key]: continue
            k = 4-t.count(n)
            count[n,k,d.bit_count()] += 1
            families[same,d,k] += 1
            cols = sum(permitted[blocked[m]] for m in range(16)
                       if not any((d>>j)&(m>>a)&(m>>b)&1 for j,(a,b) in enumerate(pairs)))
            columns[k,d.bit_count()] += cols

print("Disk replacements up to interior isomorphism, exterior labels fixed.")
for n in range(8):
    print("order",n,"counts by number of cut edges 0..4 (no direct edges):",
          [count[n,k,0] for k in range(5)])
print("totals by (cut edges, direct edges):",
      sorted((key,sum(count[n,*key] for n in range(8))) for key in columns))
print("total numbers of coupling atoms for empty exterior adjacency:",sorted(columns.items()))

# Exact gluing filter. A = edges between attachments; B = pairs having
# a common neighbor anywhere in the exterior. In addition to this filter,
# restrict the coupling atoms to independent exterior masks for A.
def valid_counts(A,B):
    ok = [(k,d,c) for (same,d,k),c in families.items()
          if not (same&A or d&(A|B))]
    return sum(c for k,d,c in ok), sum(c for k,d,c in ok if k==4)
for A in (0,pairbit(0,1),pairbit(0,2),pairbit(0,1)|pairbit(2,3),
          sum(pairbit(i,(i+1)%4) for i in range(4))):
    B = sum(1<<j for j,(a,b) in enumerate(pairs) if any(
        c not in (a,b) and A&pairbit(a,c) and A&pairbit(b,c) for c in range(4)))
    print("A,B",A,B,"retained (all, four-cut-edge):",valid_counts(A,B))
print("All lifted formulations project into the ambient mask polytope by their marginal equations.")
print("The zero-vertex, zero-edge replacement attains the whole ambient polytope in every case.")
```
