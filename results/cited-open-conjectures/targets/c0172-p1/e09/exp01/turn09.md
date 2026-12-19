```python
from collections import Counter
from itertools import combinations, permutations, product
import networkx as nx

# Close the cases needed to pass from disks to arbitrary block-cut trees.
# A 2-connected subcubic disk has e=3n-3-b >= 2n-3 and 2e<=3n,
# hence n<=6. Enumerate *all* rotations, not one embedding per graph.
small = []
for idx,G in enumerate(nx.graph_atlas_g()):
    n = len(G)
    if not 3 <= n <= 6 or not nx.is_biconnected(G) or max(dict(G.degree()).values())>3:
        continue
    E = {(a,b) for a in G for b in G[a]}
    rots = []
    for x in range(n):
        p = sorted(G[x])
        rots.append([(p[0],)+tail for tail in permutations(p[1:])])
    good = 0
    for R in product(*rots):
        nxt = {(a,b):(b,p[(j+1)%len(p)]) for b,p in enumerate(R)
               for j,a in enumerate(p)}
        rem = E.copy()
        lens = []
        while rem:
            e = next(iter(rem))
            s = 0
            while e in rem:
                rem.remove(e)
                s += 1
                e = nxt[e]
            lens.append(s)
        if n-len(E)//2+len(lens)==2 and sum(t!=3 for t in lens)<=1:
            good += 1
    if good:
        cnt = sum(all(len({w[y] for y in G[x]})==len(G[x]) for x in G)
                  for w in product(range(4),repeat=n))
        assert cnt>0
        small.append((idx,n,len(E)//2,good,cnt))
print("all subcubic disk blocks (Atlas id,n,e,sphere rotations admitting outer,valid maps)",small)

# A wheel component must be colorable even when it is in an *unmarked*
# block and its hub degree is arbitrarily large. Close the step-2 paths
# to a cycle; use only the three colors other than the hub color.
C = range(3)
W = {(a,b,a,b,(1<<a)|(1<<b)) for a,b in product(C,repeat=2)}
visited, wheel = {}, {}
r = 2
while frozenset(W) not in visited:
    visited[frozenset(W)] = r
    if r>=4:
        palettes = sorted({m.bit_count() for a,b,y,z,m in W if y!=a and z!=b})
        wheel[r] = palettes
        assert 3 in palettes
    W = {(a,b,z,t,m|(1<<t)) for a,b,y,z,m in W for t in C if t!=y}
    r += 1
print("closed wheel attainable palette sizes",wheel,
      "complete boundary-state repeat",r,visited[frozenset(W)])

# For a cut vertex, freeze its color at 0 AND freeze the actual palette
# supplied by the incoming block. Each child may independently permute
# its four colors fixing 0. For a bridge prescribe a proper edge. For a
# non-bridge use only min(local degree,3) colors already witnessed.
def parts(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in parts(n-i,i):
            yield (i,)+p
def cards(x):
    return [frozenset(s) for s in combinations(range(4),min(3,x))
            if x!=1 or 0 not in s]
P = [(0,)+s for s in permutations((1,2,3))]
def orbit(S):
    return {frozenset(p[c] for c in S) for p in P}
cut = Counter()
for d in (2,3,4,5):
    for split in parts(d):
        if len(split)<2:
            continue
        for parent_size in set(split):
            children = list(split)
            children.remove(parent_size)
            # One representative per child palette orbit.
            child_orbits = [set(frozenset(orbit(s)) for s in cards(t)) for t in children]
            for fixed in cards(parent_size):
                for os in product(*child_orbits):
                    best = max(len(fixed.union(*z)) for z in product(*os))
                    cut[d,best] += 1
                    assert best>=min(3,d),(d,split,fixed,os)
print("fixed-parent cut profiles by (total degree,best union size)",dict(sorted(cut.items())))

# Independent exact end-to-end control on disks glued at a degree-4
# cut target: 2+2, and each summand may force or avoid its own color.
# Use triangles and diamonds, gluing only at degree-two vertices.
pieces = [[(0,1),(1,2),(2,0)],
          [(0,1),(0,2),(1,2),(1,3),(2,3)]]
for i,j in combinations(range(3),2):
    # Three unordered block pairs with repetition.
    a,b = [(0,0),(0,1),(1,1)][{(0,1):0,(0,2):1,(1,2):2}[i,j]]
    G = nx.Graph(pieces[a])
    k = len(G)-1
    G.add_edges_from((x+k if x else 0,y+k if y else 0) for x,y in pieces[b])
    H = Counter()
    for w in product(range(4),repeat=len(G)):
        if all(len({w[y] for y in G[x]})>=min(3,len(G[x])) for x in G if x):
            H[len({w[y] for y in G[0]})] += 1
    print("cut control",a,b,"guard-valid maps by target palette",dict(sorted(H.items())),
          "full maps",H[3]+H[4])
```
