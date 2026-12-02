```python
import base64, json, shutil, subprocess, tempfile, zlib
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="three-port-"))
print("Workspace:", str(work), flush=True)

def bits(g):
    return tuple(sum(1 << v for v in g[u]) for u in range(len(g)))

def canonical(a, root=None):
    n = len(a)
    def visit(part):
        while True:
            masks = [sum(1 << v for v in cell) for cell in part]
            new = []
            for cell in part:
                groups = {}
                for v in cell:
                    key = tuple((a[v] & m).bit_count() for m in masks)
                    groups.setdefault(key, []).append(v)
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(part):
                break
            part = new
        if len(part) == n:
            order = [c[0] for c in part]
            return tuple(sum(((a[v] >> w) & 1) << j for j, w in enumerate(order))
                         for v in order)
        i = min((i for i,c in enumerate(part) if len(c)>1), key=lambda i:len(part[i]))
        cell = part[i]
        reps = []
        for v in cell:
            if any(((a[v]^a[w]) & ~((1<<v)|(1<<w))) == 0 for w in reps):
                continue
            reps.append(v)
        return min(visit(part[:i]+[[v],[w for w in cell if w!=v]]+part[i+1:]) for v in reps)
    return visit([list(range(n))] if root is None else [[root],[v for v in range(n) if v!=root]])

def switch_catalogue(n):
    # All simple realizations of one degree sequence are connected by 2-switches.
    # Include disconnected intermediates; take connected representatives only at the end.
    g = nx.cycle_graph(n)
    g.add_edges_from((i,i+n//2) for i in range(n//2))
    start = bits(g)
    q = deque([start])
    seen = {canonical(start)}
    out = []
    while q:
        a = q.popleft()
        es = [(i,j) for i in range(n) for j in range(i+1,n) if (a[i]>>j)&1]
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(es)
        if nx.is_connected(g):
            out.append(g)
        for (u,v),(x,y) in combinations(es,2):
            if len({u,v,x,y}) != 4:
                continue
            for s,t in ((x,y),(y,x)):
                if ((a[u]>>s)|(a[v]>>t))&1:
                    continue
                b = list(a)
                for i,j in ((u,v),(s,t),(u,s),(v,t)):
                    b[i] ^= 1<<j
                    b[j] ^= 1<<i
                b = tuple(b)
                k = canonical(b)
                if k not in seen:
                    seen.add(k)
                    q.append(b)
    return out

geng = shutil.which("nauty-geng") or shutil.which("geng")
catalog = {}
root_reps = {}
for n, expected in ((4,1),(6,2),(8,5),(10,19),(12,85)):
    if geng:
        run = subprocess.run([geng,"-q","-c","-d3","-D3",str(n)],
                             check=True, stdout=subprocess.PIPE)
        gs = [nx.from_graph6_bytes(s) for s in run.stdout.splitlines() if s]
    else:
        gs = switch_catalogue(n)
    assert len(gs) == expected
    for g in gs:
        assert len(g)==n and nx.is_connected(g) and all(d==3 for _,d in g.degree())
        code = nx.to_graph6_bytes(g,header=False).strip().decode()
        a = bits(g)
        roots = {}
        for v in g:
            roots.setdefault(canonical(a,v),v)
        root_reps[code] = sorted(roots.values())
    catalog[n] = sorted(nx.to_graph6_bytes(g,header=False).strip().decode() for g in gs)
    print("order, cubic types, rooted types:", n, len(gs),
          sum(len(root_reps[c]) for c in catalog[n]), flush=True)

payload = json.dumps(root_reps,sort_keys=True,separators=(",",":")).encode()
(work/"roots.json").write_bytes(payload)
print("Generator:", geng or "exact 2-switch closure")
print("Portable compressed catalogue (graph6 -> root orbit representatives):")
print(base64.b85encode(zlib.compress(payload,9)).decode())
```
