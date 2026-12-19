```python
from pathlib import Path
import sys
work = Path("/tmp/shore3_142z5y4u")
sys.path.insert(0,str(work))
from shore import *

src = r'''
from itertools import permutations
import pickle

rim = {(i,i+1) for i in range(12)} | {(0,12)}
path = {(i,i+1) for i in range(7)}
forbidden = {e for e in incidence(L) if max(e)<8} - path

def canon(F):
    # The ordered seam fixes both ends and the orientation of the outer
    # cycle, hence fixes all 13 boundary vertices. Only new interiors move.
    n = 1+max(map(max,F))
    if n<=14:
        return tuple(sorted(F))
    best = None
    for p in permutations(range(13,n)):
        h = (*range(13),*p)
        z = tuple(sorted(tuple(sorted(h[v] for v in f)) for f in F))
        if best is None or z<best:
            best=z
    return best

def tri(a,b,c):
    return tuple(sorted((a,b,c)))

def edits(F):
    E = incidence(F)
    n = 1+max(map(max,F))
    fs = set(F)
    for a,b,c in F:
        yield canon((fs-{(a,b,c)}) | {tri(a,b,n),tri(b,c,n),tri(c,a,n)})
    for (u,v),around in E.items():
        if len(around)==1:
            continue
        f,g = around
        a, = set(f)-{u,v}
        b, = set(g)-{u,v}
        rest = fs-{f,g}
        if tuple(sorted((a,b))) not in E:
            yield canon(rest | {tri(a,b,u),tri(a,b,v)})
        yield canon(rest | {tri(n,u,a),tri(n,v,a),tri(n,u,b),tri(n,v,b)})

def check(F):
    n,N,I = data(F)
    E = incidence(F)
    assert {e for e,fs in E.items() if len(fs)==1}==rim
    assert all(1<=len(fs)<=2 for fs in E.values())
    assert len(F)==2*n-15 and n-len(E)+len(F)==1
    assert all(N)
    # Verify vertex links are single paths (boundary) or cycles (interior).
    for v in range(n):
        link = defaultdict(set)
        for j in I[v]:
            a,b = set(F[j])-{v}
            link[a].add(b); link[b].add(a)
        assert all(len(s) in (1,2) for s in link.values())
        assert sum(len(s)==1 for s in link.values())==(2 if v<13 else 0)
        seen = set(); todo = [next(iter(link))]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u); todo.extend(link[u]-seen)
        assert seen==N[v]

def legal(F):
    return not (incidence(F).keys() & forbidden)

def generate():
    levels = [[R]]
    seen = {R}
    for depth in range(1,4):
        nxt = set()
        for F in levels[-1]:
            nxt.update(edits(F))
        nxt -= seen
        levels.append(sorted(nxt))
        seen.update(nxt)
    return levels
'''
(work/"editspace.py").write_text("from shore import *\n"+src)
exec(src)
levels = generate()
print("forbidden common edges",sorted(forbidden))
for d,lev in enumerate(levels):
    for F in lev:
        check(F)
    ok = [F for F in lev if legal(F)]
    print("depth",d,"unique",len(lev),"legal",len(ok),
          "legal by number of faces",sorted(Counter(map(len,ok)).items()),
          "legal markings",sum(1<<len(F) for F in ok))
with (work/"levels.pkl").open("wb") as f:
    pickle.dump(levels,f)
```
