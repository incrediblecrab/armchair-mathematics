```python
from pathlib import Path
import sys
work = Path("/tmp/slit14_3uyof8tp")
sys.path.insert(0,str(work))
src = r'''
from slit import *

left = {(f[i],f[(i+1)%3]):tuple(sorted(f)) for f in oriented for i in range(3)}

def paths(length,deleted=None):
    if deleted is None:
        g,starts,maps = L,set(L),autos
    else:
        g,starts,_ = disk(f for f in F if deleted not in f)
        maps = [a for a in autos if a[deleted]==deleted]
    def grow(p):
        if len(p)==length+1:
            orbit = [tuple(a[v] for v in p) for a in maps]
            if deleted is None: orbit += [q[::-1] for q in orbit]
            if p==min(orbit): yield p
            return
        for v in sorted(g[p[-1]]):
            if v in p or any(g.has_edge(u,v) for u in p[:-1]): continue
            if deleted is not None and v in starts: continue
            yield from grow(p+(v,))
    for v in sorted(starts): yield from grow((v,))

def slit(p,deleted=None):
    fs = [f for f in F if deleted not in f]
    oldrim = set() if deleted is None else disk(fs)[1]
    split = p[1:-1] if deleted is None else p[:-1]
    cuts = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
    copies = {v:18+i for i,v in enumerate(split)}
    rename = {}
    for i,v in enumerate(p[:-1]):
        if v not in copies: continue
        loc = nx.Graph()
        loc.add_nodes_from(f for f in fs if v in f)
        for f,h in it.combinations(loc,2):
            edge = tuple(sorted(set(f)&set(h)))
            if len(edge)==2 and edge not in cuts: loc.add_edge(f,h)
        assert nx.number_connected_components(loc)==2
        keep = nx.node_connected_component(loc,left[v,p[i+1]])
        if i: assert left[p[i-1],v] in keep
        for f in loc:
            rename[f,v] = v if f in keep else copies[v]
    g,r,out = disk(tuple(rename.get((f,v),v) for v in f) for f in fs)
    assert len(out)==len(fs)==len(set(out)) and len(g)==len(L)-(deleted is not None)+len(split)
    assert len(r)==len(oldrim)+2*(len(p)-1)
    assert r==oldrim|set(p)|set(copies.values())
    A,B = set(split),set(copies.values())
    return g,r,out,A,B
'''
(work/"cut.py").write_text(src)
from cut import *
import time
for ell in (3,4,5,6):
    print("path orbits",ell,"sphere",len(list(paths(ell))),"L-4",len(list(paths(ell,4))),flush=True)
rows = defaultdict(list)
start=time.monotonic()
for p in paths(3):
    g,r,fs,A,B=slit(p)
    assert len(g)==20
    cases = {"bare":(), "all":fs, "protect rim":maximal(fs,r),
             "protect low":maximal(fs,[v for v in g if len(g[v])<=3]),
             "protect split":maximal(fs,A|B), "protect left":maximal(fs,A),
             "protect right":maximal(fs,B)}
    for side,other,name in ((A,B,"left only"),(B,A,"right only")):
        cases[name]=tuple(f for f in fs if side.intersection(f) and not other.intersection(f))
    cache={}
    for name,m in cases.items():
        if m not in cache: cache[m]=count(g,fs,m)
        rows[name].append((cache[m],p,len(m)))
for name,v in rows.items():
    print(name,"orbits",len(v),"pinned core min",min(v),"max",max(v),flush=True)
c,p,k=min(min(v) for v in rows.values())
print("overall minimum",c,p,k,"seconds",round(time.monotonic()-start,2),flush=True)
```
