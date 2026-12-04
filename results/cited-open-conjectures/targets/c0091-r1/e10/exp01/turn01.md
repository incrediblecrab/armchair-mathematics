```python
from pathlib import Path
import itertools as it
import shutil
import networkx as nx

cwd = Path.cwd()
print("Workspace files (relative name, bytes):")
for p in it.islice((p for p in cwd.rglob("*") if p.is_file()), 100):
    print(p.relative_to(cwd), p.stat().st_size)
print("C++ compiler:", shutil.which("g++") or shutil.which("clang++"))

def cycle(g, *vs):
    nx.add_cycle(g, vs)

def core():
    g = nx.Graph([(0,1)])
    for w,(u,v) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)], 4):
        g.add_edges_from([(u,w),(w,v)])
    return g

def cut_shores():
    h = core()
    cycle(h,9,10,11,12,13)
    j = nx.Graph()
    for c in [(0,1,2),(5,8,9),(3,6,4,7)]:
        cycle(j,*c)
    for tag,g,joins in [
        ("H",h,[(i,i+5) for i in range(4,9)]),
        ("J",j,[(0,3),(1,4),(2,5),(6,8),(7,9)])]:
        g.add_edges_from(joins)
        for inds in it.combinations(range(5),3):
            s = g.copy()
            s.remove_edges_from(joins[i] for i in inds)
            if nx.is_connected(s):
                yield tag+"".join(map(str,inds)),s
    for name,g,t in [("P",nx.cycle_graph(5),0),("K02",core(),4),("K23",core(),8)]:
        n = len(g)
        cycle(g,n,n+1,n+2)
        g.add_edge(t,n)
        yield name,g

shores = list(cut_shores())
for name,g in shores:
    ports = sorted(v for v,d in g.degree if d==2)
    assert len(ports)==6 and all(d in (2,3) for _,d in g.degree)
    print(name,len(g),ports)
idle = sorted({tuple(dict(zip(dict.fromkeys(row), range(len(set(row)))))[v] for v in row)
               for ab in it.permutations(range(4),2) for cd in it.permutations(range(4),2)
               for row in [ab+cd]})
print("Ordered idle-pair representatives:", idle)
```
