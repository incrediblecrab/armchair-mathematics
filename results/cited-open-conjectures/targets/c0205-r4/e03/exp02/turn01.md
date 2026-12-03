```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json, shutil, subprocess, tempfile
import networkx as nx
import numpy as np

work = Path(tempfile.mkdtemp(prefix="cubic_matching_", dir=".")).resolve()
print("Work directory:", work, flush=True)
expected = {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509}
geng = shutil.which("geng") or shutil.which("nauty-geng")
levels = {4: [tuple(combinations(range(4), 2))]}

def generate(n):
    if geng:
        data = subprocess.check_output([geng, "-cq", "-d3", "-D3", str(n)])
        return [tuple(nx.from_graph6_bytes(s).edges()) for s in data.splitlines()]

    reps, buckets = [], defaultdict(list)
    def add(edges):
        edges = tuple(sorted((min(a,b), max(a,b)) for a,b in edges))
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        if not nx.is_connected(g):
            return
        assert len(edges) == len(set(edges)) == 3*n//2
        assert all(g.degree(v) == 3 and not g.has_edge(v,v) for v in g)
        A = np.zeros((n,n), dtype=np.int64)
        x,y = np.array(edges).T
        A[x,y] = A[y,x] = 1
        P = A @ A
        diag = []
        for _ in range(3,n+1):
            P = P @ A
            diag.append(P.diagonal())
        labels = list(zip(*(d.tolist() for d in diag)))
        key = tuple(sorted(labels))
        for v in range(n):
            g.nodes[v]["walks"] = labels[v]
        # The walk invariant selects a bucket; only exact isomorphism merges graphs.
        for h in buckets[key]:
            if hasattr(nx, "vf2pp_is_isomorphic"):
                same = nx.vf2pp_is_isomorphic(g,h,node_label="walks")
            else:
                same = nx.is_isomorphic(g,h,node_match=lambda a,b: a["walks"] == b["walks"])
            if same:
                return
        buckets[key].append(g)
        reps.append(edges)

    x,y = n-2,n-1
    def insert(E,i,j):
        a,b = E[i]
        c,d = E[j]
        add([e for t,e in enumerate(E) if t not in (i,j)] +
            [(a,x),(b,x),(c,y),(d,y),(x,y)])

    for E in levels[n-2]:
        for i,j in combinations(range(len(E)),2):
            insert(E,i,j)
    for m in range(4,(n-2)//2+1,2):
        for L in levels[m]:
            for R in levels[n-2-m]:
                E = L + tuple((a+m,b+m) for a,b in R)
                for i in range(len(L)):
                    for j in range(len(L),len(E)):
                        insert(E,i,j)
    if n-4 in levels:
        a,b,c,d = range(n-4,n)
        for E in levels[n-4]:
            for i,(u,v) in enumerate(E):
                add(E[:i]+E[i+1:]+((u,a),(a,b),(a,c),(b,c),(b,d),(c,d),(d,v)))

    idx = 0
    while len(reps) < expected[n] and idx < len(reps):
        E = reps[idx]
        idx += 1
        edge_set = set(E)
        for i,j in combinations(range(len(E)),2):
            a,b = E[i]
            c,d = E[j]
            if len({a,b,c,d}) != 4:
                continue
            for s,t in [(c,d),(d,c)]:
                if tuple(sorted((a,s))) not in edge_set and tuple(sorted((b,t))) not in edge_set:
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,s),(b,t)))
    return reps

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def components(adj, live):
    parts = []
    while live:
        todo = live & -live
        comp = 0
        while todo:
            b = todo & -todo
            todo ^= b
            comp |= b
            todo |= adj[b.bit_length()-1] & live & ~comp
        parts.append(comp)
        live ^= comp
    return parts

for n in (6,8,10,12,14):
    levels[n] = generate(n)
    assert len(levels[n]) == expected[n], (n,len(levels[n]))
    print("Census:", n, len(levels[n]), flush=True)
    if n < 12:
        continue
    full = (1<<n)-1
    inventory = []
    stats = Counter()
    for core_id,E in enumerate(levels[n]):
        adj = [0]*n
        for u,v in E:
            adj[u] |= 1<<v
            adj[v] |= 1<<u
        assert all(x.bit_count() == 3 for x in adj)
        assert len(components(adj,full)) == 1
        eligible = [0]*n
        cuts = []
        for size in range(3):
            for S in combinations(range(n),size):
                live = full ^ sum(1<<s for s in S)
                parts = components(adj,live)
                if len(parts) == 1:
                    continue
                cuts.append((full^live,parts))
                for part in parts:
                    for v in bits(part):
                        eligible[v] |= live ^ part
        assert all(not (eligible[v] & (adj[v] | (1<<v))) for v in range(n))
        @lru_cache(None)
        def count(mask):
            if not mask:
                return 1
            u = (mask & -mask).bit_length()-1
            rest = mask ^ (1<<u)
            return sum(count(rest ^ (1<<v)) for v in bits(rest & eligible[u]))
        nm = count(full)
        stats["cores"] += 1
        stats["cores_with_separator"] += bool(cuts)
        stats["cores_with_eligible_matching"] += bool(nm)
        stats["eligible_matchings"] += nm
        stats["orientations_up_to_reversal"] += nm * (1<<(n//2-1))
        inventory.append(dict(core=core_id,adj=adj,cuts=cuts,eligible=eligible,matchings=nm))
    with (work / f"cores{n}.json").open("x") as f:
        json.dump(inventory,f,separators=(",",":"))
    print(n, dict(stats), flush=True)
```
