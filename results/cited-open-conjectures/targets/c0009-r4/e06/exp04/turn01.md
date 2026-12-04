```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
import networkx as nx

def compositions(s, k):
    if k == 1:
        if s >= 1:
            yield (s,)
        return
    for i in range(1, s-k+2):
        for tail in compositions(s-i, k-1):
            yield (i,) + tail

dihedral = [tuple((r+d*i) % 5 for i in range(5))
            for r in range(5) for d in (1, -1)]

def build(t, h=None):
    G = nx.Graph()
    parts, marks = [], set()
    for i, size in enumerate(t):
        part = list(range(len(G), len(G)+size))
        G.add_nodes_from(part)
        parts.append(part)
        if h is not None:
            marks.update(part[:h[i]])
    for i in range(5):
        G.add_edges_from((x, y) for x in parts[i] for y in parts[(i+1)%5]
                         if x not in marks or y not in marks)
    if h is not None:
        z = len(G)
        G.add_node(z)
        G.add_edges_from((z, x) for x in marks)
    return G

def quotient(G):
    twins = defaultdict(list)
    for v in G:
        twins[frozenset(G[v])].append(v)
    classes = list(twins.values())
    Q = nx.Graph()
    for i, c in enumerate(classes):
        Q.add_node(i, w=len(c))
        for j in range(i):
            if G.has_edge(c[0], classes[j][0]):
                Q.add_edge(i, j)
    return Q

def certificate(G, a):
    p = tuple(i//2 if i%2 == 0 else a-1-i//2 for i in range(a))
    paths = [tuple(zip(q, q[1:])) for q in (p, tuple(a-1-x for x in p))]
    B = [set(G[i]) for i in range(len(G))]
    counts = [0, 0]
    for s in combinations(range(len(G)), a):
        for k, path in enumerate(paths):
            if all(s[j] not in B[s[i]] for i, j in path):
                counts[k] += 1
    return (*counts, sum(nx.triangles(G).values())//3)

seed_t, seed_h = (5,4,4,4,4), (5,0,2,2,0)
seed = build(seed_t, seed_h)
print("Seed: consecutive classes, marks first in each class, z last:",
      "blue edges", seed.number_of_edges(), "(I,R,C)", certificate(seed, 10),
      flush=True)

for n, D in [(22,9), (25,10)]:
    emin = comb(n-D+1, 2)
    seen = defaultdict(list)
    for e in (0, 1):
        stat = Counter()
        new = []
        for t in compositions(n-e, 5):
            if any(t[i]+t[(i+2)%5] > D for i in range(5)):
                continue
            if t != min(tuple(t[i] for i in p) for p in dihedral):
                continue
            stab = [p for p in dihedral if tuple(t[i] for i in p) == t]
            for h in (product(*(range(s+1) for s in t)) if e else [None]):
                if e:
                    if h != min(tuple(h[i] for i in p) for p in stab):
                        continue
                    full = [i for i in range(5) if h[i] == t[i]]
                    # Choose an unmarked pentagon vertex in each class if possible.
                    # If one class is fully marked, its pentagon vertex sees z;
                    # every ordinary vertex in its adjacent classes must see that vertex.
                    if len(full) > 1 or (full and
                         (h[(full[0]-1)%5] or h[(full[0]+1)%5])):
                        continue
                stat["pentagon signatures"] += 1
                m = sum(t[i]*t[(i+1)%5] for i in range(5))
                if e:
                    m += sum(h)-sum(h[i]*h[(i+1)%5] for i in range(5))
                if m < emin:
                    continue
                # With z present, only unmarked vertices join it. Without z,
                # unmarked occupied types U are independent in C5; all marked
                # vertices outside the open neighborhood of U may join them.
                if e:
                    Ulist = [()] + [(i,) for i in range(5)] + [
                        (i,(i+2)%5) for i in range(5)]
                    alpha = 0
                    for U in Ulist:
                        w = sum(t[i]-h[i] for i in U)
                        forbidden = {(i+d)%5 for i in U for d in (-1,1)}
                        alpha = max(alpha, 1+w, w+sum(h[i] for i in range(5)
                                                    if i not in forbidden))
                    if alpha > D:
                        continue
                stat["pass edge and alpha bounds"] += 1
                G = build(t, h)
                assert G.number_of_edges() == m and max(dict(G.degree()).values()) <= D
                assert not any(nx.triangles(G).values())
                # A nonmaximal graph can be completed first: adding blue edges
                # cannot increase the exceptions on its existing pentagon.
                if any(not (G[u].keys() & G[v].keys()) for u,v in nx.non_edges(G)):
                    continue
                stat["maximal triangle-free signatures"] += 1
                Q = quotient(G)
                key = (len(Q), m, tuple(sorted((Q.nodes[i]["w"], Q.degree(i))
                                               for i in Q)))
                if any(nx.is_isomorphic(Q, old,
                       node_match=lambda x,y: x["w"] == y["w"]) for old in seen[key]):
                    continue
                seen[key].append(Q)
                new.append((t,h,m,len(Q)))
        print("n", n, "exceptions", e, dict(stat),
              "new weighted isomorphism classes", len(new), flush=True)
        for signature in new:
            print("  representative", signature)
        print(flush=True)
```
