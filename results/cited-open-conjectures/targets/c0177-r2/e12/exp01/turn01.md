```python
import sys, shutil, importlib.util, tempfile, os, itertools, collections
import networkx as nx
print("python", sys.version.split()[0])
print("commands", {s:shutil.which(s) for s in ("geng","nauty-geng","g++","clang++","gcc")})
print("modules", {s:bool(importlib.util.find_spec(s)) for s in ("pynauty","igraph","pysat","numba")})
work = tempfile.mkdtemp(prefix="packing_lobes_")
print("workspace",work)

def root_profiles(g, root):
    d=dict(nx.all_pairs_shortest_path_length(g))
    n=len(g); rad=(1,1,2,3)
    forbidden=[[sum(1<<j for j in g if j<i and d[i][j]<=r) for r in rad] for i in range(n)]
    masks=[0]*4; ans=set(); total=0
    def visit(i):
        nonlocal total
        if i==n:
            total+=1
            ans.add(tuple(min([r+1]+[d[root][j] for j in g if m>>j&1]) for r,m in zip(rad,masks)))
            return
        for c in range(4):
            if masks[c]&forbidden[i][c]: continue
            masks[c]^=1<<i
            visit(i+1)
            masks[c]^=1<<i
    visit(0)
    return total,sorted(ans)
counts=collections.Counter(); signatures=set()
for g in nx.graph_atlas_g():
    if not g or not nx.is_connected(g): continue
    ds=[v for _,v in g.degree()]
    if ds.count(2)!=1 or any(v not in (2,3) for v in ds): continue
    r=ds.index(2); n,s=root_profiles(g,r)
    counts[len(g),g.has_edge(*list(g[r]))]+=1; signatures.add(tuple(s))
    assert n and any(t[2]>1 or t[3]>2 for t in s)
print("atlas one-ports by (order, suppression parallel)",dict(counts),"distinct full tables",len(signatures))
```

