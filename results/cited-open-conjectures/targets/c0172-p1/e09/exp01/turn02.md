```python
from collections import Counter
from itertools import permutations, product
import networkx as nx

# All blocked pointed graphs from turn 1; each guard tuple is inclusion-minimal.
rows = [
    (42,  (0,1,2,3),   [(0,1,2,3)]),
    (102, (0,1,2,5),   [(0,1,2,3,4,5)]),
    (117, (2,3,4,5),   [(2,3,4,5)]),
    (130, (1,2,4,5),   [(0,1,2,4,5),(1,2,3,4,5)]),
    (339, (0,4,5,6),   [(0,1,2,4,5,6)]),
    (349, (3,4,5,6),   [(1,2,3,4,5,6)]),
    (388, (0,1,2,3),   [(0,1,2,3)]),
    (420, (1,2,4,5),   [(1,2,4,5)]),
    (429, (0,1,5,6),   [(0,1,3,5,6)]),
    (443, (0,1,5,6),   [(0,1,2,3,5,6)]),
    (447, (0,3,5,6),   [(0,1,2,3,5,6)]),
    (447, (0,3,4,5,6), [(0,1,2,3,5,6),(0,1,2,4,5,6)]),
    (551, (0,1,2,5),   [(0,1,2,5)]),
    (569, (1,3,4,6),   [(1,2,3,4,5,6)])
]

def sphere_faces(G, v):
    choices = []
    for x in range(len(G)):
        nbr = sorted(G[x])
        opts = [(nbr[0],) + p for p in permutations(nbr[1:])]
        if x == v:  # exactly one of each globally reflected pair
            opts = [p for p in opts if p[1] < p[-1]]
        choices.append(opts)
    req = 2 - len(G) + G.number_of_edges()
    darts = {(a,b) for a in G for b in G[a]}
    for rot in product(*choices):
        nxt = {(a,b): (b,p[(i+1) % len(p)])
               for b,p in enumerate(rot) for i,a in enumerate(p)}
        rem = darts.copy()
        faces = []
        while rem:
            e = next(iter(rem))
            f = []
            while e in rem:
                rem.remove(e)
                f.append(e[0])
                e = nxt[e]
            faces.append(tuple(f))
        if len(faces) == req:
            yield faces

def edge(a,b):
    return min(a,b), max(a,b)

def forced_diagonals(face, locked, original):
    f = list(face)
    added = set()
    while len(f) > 3:
        i = next((i for i,x in enumerate(f) if x in locked), None)
        if i is None:
            break
        a, b = f[i-1], f[(i+1) % len(f)]
        e = edge(a,b)
        # The sector at the locked corner must itself become triangle a,x,b.
        # An already existing edge cannot be redrawn through this sector.
        if a == b or a in locked or b in locked or e in original or e in added:
            return None
        added.add(e)
        f.pop(i)
    # A remaining unlocked facial walk, even with repeated vertices, admits
    # a triangular collar with one fresh inner vertex per boundary occurrence.
    return frozenset(added)

atlas = nx.graph_atlas_g()
totals, distribution = Counter(), Counter()
for idx, target_neighbors, guard_sets in rows:
    G = atlas[idx].copy()
    v = len(G)
    G.add_edges_from((v,x) for x in target_neighbors)
    E = {edge(a,b) for a,b in G.edges()}
    local = Counter()
    best = [100] * len(guard_sets)
    for faces in sphere_faces(G,v):
        local["sphere_rotations"] += 1
        for j,guards in enumerate(guard_sets):
            locked = {v,*guards}
            F = [forced_diagonals(f,locked,E) for f in faces]
            bad = sum(s is None for s in F)
            distribution[len(G),len(target_neighbors),bad] += 1
            best[j] = min(best[j],bad)
            for outer in range(len(F)):
                local["outer_trials"] += 1
                needed = [s for i,s in enumerate(F) if i != outer]
                if any(s is None for s in needed):
                    continue
                if sum(map(len,needed)) != len(set().union(*needed)):
                    local["cross_face_duplicate"] += 1
                    continue
                local["completions_possible"] += 1
                print("CANDIDATE",idx,target_neighbors,guards,"outer",outer,
                      "facial walks",faces,"diagonals",needed,flush=True)
    assert local["sphere_rotations"] > 0
    totals.update(local)
    print("core",idx,target_neighbors,"best #individually unfillable faces",
          best,"counts",dict(local),flush=True)
print("totals",dict(totals),"histogram (order,target degree,unfillable faces)",
      dict(sorted(distribution.items())))
```
