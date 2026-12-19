```python
from itertools import combinations, product
from collections import Counter

# A uniform sufficient interface entry: distinct surviving port colors,
# and a prescribed color absent from the ports supplied strictly inside
# to EVERY port. Test closure, including all leaves and root joins.
C = range(4)

def sphere(kind):
    n = 4 if kind == "T" else 6
    edges = set(e for e in combinations(range(n), 2)
                if kind == "T" or e[1]-e[0] != 3)
    faces = [f for f in combinations(range(n), 3)
             if all(e in edges for e in combinations(f, 2))]
    return tuple(range(n)), edges, faces

def setup(kind, puncture=False, root=False):
    if kind == "W":
        vertices = tuple(range(6))
        faces = [(0,i,1+i%5) for i in range(1,6)]
        edges = {tuple(sorted(e)) for f in faces for e in combinations(f,2)}
        ports = ()
    else:
        vertices, edges, faces = sphere(kind)
        ports = () if root else ((0,1) if puncture else (0,1,2))
        if not root:
            faces = [f for f in faces if f != (0,1,2)]
        if puncture:
            vertices = tuple(v for v in vertices if v != 2)
            edges = {e for e in edges if 2 not in e}
            faces = [tuple(v for v in f if v != 2) for f in faces]
    adj = {v: {u for u in vertices if tuple(sorted((u,v))) in edges}
           for v in vertices}
    return vertices, adj, faces, ports

def test(data, sizes=None):
    verts, adj, faces, ports = data
    fixed = dict(zip(ports, C)) if ports else {verts[0]:0}
    free = [v for v in verts if v not in fixed]
    cmaps = [fixed | dict(zip(free, vals))
             for vals in product(C, repeat=len(free))]
    hist, failures = Counter(), []
    for h in range(1<<len(faces)):
        if sizes is not None and h.bit_count() not in sizes:
            continue
        slots = [s for i,s in enumerate(faces) if (h>>i)&1]
        assert min(map(len,adj.values())) >= 2
        # Every active child gives >=1 new neighbor per incident port.
        # With base degree >=2 this determines the ACTUAL capped degree.
        deg = {v:min(3,len(adj[v])+sum(v in s for s in slots)) for v in verts}
        good = 0
        for c in cmaps:
            if any(len({c[v] for v in s}) != len(s) for s in slots):
                continue
            base = {v:sum(1<<a for a in {c[u] for u in adj[v]}) for v in verts}
            inner = {v:sum(1<<a for a in {c[u] for u in adj[v] if u not in ports})
                     for v in ports}
            choices = [tuple(set(C)-{c[v] for v in s}) for s in slots]
            for supplies in product(*choices):
                seen = base.copy()
                strict = inner.copy()
                for s,a in zip(slots,supplies):
                    for v in s:
                        seen[v] |= 1<<a
                        if v in strict:
                            strict[v] |= 1<<a
                if any(seen[v].bit_count() < deg[v] for v in verts if v not in ports):
                    continue
                if any(not (strict[v] & (1<<len(ports))) for v in ports):
                    continue
                good += 1
                break
        hist[good] += 1
        if not good:
            failures.append(h)
    return dict(sorted(hist.items())),failures

for k in ("T","O"):
    for p,r in ((False,False),(True,False),(True,True)):
        print(k, "punctured",p,"root",r, "witness histogram; failing subsets:",
              test(setup(k,p,r)))
print("wheel, three ports, center color fixed:", test(setup("W"),{3}))
```
