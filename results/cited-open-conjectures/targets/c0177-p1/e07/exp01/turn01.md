```python
import os, sys, shutil, tempfile, subprocess, importlib.util
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="petersen-ports-"))
print("WORK", work)
print("tools", {s: shutil.which(s) for s in ("geng", "nauty-geng", "shortg", "g++", "drat-trim")})
print("modules", {s: importlib.util.find_spec(s) is not None for s in ("pynauty", "igraph", "pysat", "rdkit")})

src = r'''
from itertools import product, permutations, combinations
import networkx as nx

states = [(k,c,d) for k in range(4) for c in range(3) for d in range(4)
          if (c == 0) == (k == 2) and (d == 0) == (k == 3)]
sid = {s:i for i,s in enumerate(states)}
S = len(states)

def fragment(g, v):
    ports = sorted(g[v])
    if len(ports) != 3 or any(g.has_edge(x,y) for x,y in combinations(ports,2)):
        return None
    h = g.copy()
    h.remove_node(v)
    if not nx.is_connected(h): return None
    order = ports + sorted(set(h)-set(ports))
    return nx.relabel_nodes(h, {u:i for i,u in enumerate(order)})

def profiles(h):
    # Enumerate both high sets in the original fragment metric. For a
    # bipartite remainder only components containing a port need to flip.
    n = len(h)
    dist = dict(nx.all_pairs_shortest_path_length(h))
    ball = [[sum(1<<j for j in range(n) if dist[i][j]<=r)
             for i in range(n)] for r in range(4)]
    full = (1<<n)-1
    def packs(avail,r,used=0):
        yield used
        while avail:
            b = avail & -avail
            avail ^= b
            yield from packs(avail & ~ball[r][b.bit_length()-1],r,used|b)
    def highdist(i,m,r):
        return next((j for j in range(r) if ball[j][i]&m),r)
    out = {}
    for c in packs(full,2):
        for d in packs(full^c,3):
            left=full^c^d
            comps=[]
            while left:
                a=left&-left
                left ^= a
                stack=a
                signs=[a,0]
                side=0
                while stack:
                    adj=0
                    while stack:
                        b=stack&-stack
                        stack ^= b
                        adj |= ball[1][b.bit_length()-1]^b
                    if adj & signs[side]:
                        break
                    stack=adj & left
                    left ^= stack
                    side ^= 1
                    signs[side] |= stack
                else:
                    comps.append(signs)
                    continue
                break
            else:
                fixed=sum(x for x,y in comps if not ((x|y)&7))
                active=[(x,y) for x,y in comps if (x|y)&7]
                cd=[(highdist(i,c,2),highdist(i,d,3)) for i in range(3)]
                for flips in product((0,1), repeat=len(active)):
                    a=fixed|sum(z[f] for z,f in zip(active,flips))
                    def col(i):
                        return 2 if c>>i&1 else 3 if d>>i&1 else 0 if a>>i&1 else 1
                    key=tuple(sid[(col(i),*cd[i])] for i in range(3))
                    if key not in out:
                        out[key]=''.join("ABCD"[col(i)] for i in range(n))
    return out

def checked(h,w):
    return len(w)==len(h) and all(w[i]!=w[j] or dist>(1,1,2,3)["ABCD".index(w[i])]
        for i,ds in nx.all_pairs_shortest_path_length(h) for j,dist in ds.items() if i<j)
'''
(work/"ports.py").write_text(src)
sys.path.insert(0,str(work))
from ports import *
for name,g in [("K33",nx.complete_bipartite_graph(3,3)), ("cube",nx.cubical_graph()),
               ("Petersen",nx.petersen_graph()), ("dodecahedron",nx.dodecahedral_graph())]:
    h=fragment(g,0)
    tab=profiles(h)
    assert all(checked(h,w) for w in set(tab.values()))
    patterns={}
    for t in tab:
        st=[states[i] for i in t]
        if all(k<2 for k,c,d in st):
            p=''.join("AB"[k] for k,c,d in st)
            patterns[p]=max(patterns.get(p,-1),sum(d>=2 for k,c,d in st))
    print(name, "exact triples", len(tab), "low signs -> max ports at D-distance >=2", sorted(patterns.items()))
geng=shutil.which("geng") or shutil.which("nauty-geng")
if geng:
    for n in range(4,17,2):
        result=subprocess.run([geng,"-cq","-d3","-D3",str(n)],check=True,capture_output=True,timeout=100)
        (work/f"cubic{n}.g6").write_bytes(result.stdout)
        print("census",n,len(result.stdout.splitlines()))
```
