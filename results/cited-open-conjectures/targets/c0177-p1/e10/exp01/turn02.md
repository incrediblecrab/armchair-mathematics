```python
# Generate the five-port pieces themselves, rather than relying on a cubic
# graph catalogue. Capping any output with C5 realizes the requested deletion.
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import pickle, tempfile, time
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="fiveport-"))
print("workspace", work, flush=True)
src = r'''
from collections import Counter
from itertools import combinations, combinations_with_replacement

def edge(u,v):
    return min(u,v), max(u,v)

def canonical(E, orders=False):
    n = 1+max(max(e) for e in E)
    M = [[0]*n for _ in range(n)]
    for u,v in E:
        M[u][v] += 1
        if u != v:
            M[v][u] += 1
    best, leaves = None, []
    def visit(part):
        nonlocal best, leaves
        while True:
            out = []
            for block in part:
                if len(block)==1:
                    out.append(block)
                    continue
                groups = {}
                for u in block:
                    sig = (M[u][u],) + tuple(sum(M[u][v] for v in b) for b in part)
                    groups.setdefault(sig, []).append(u)
                out.extend(groups[k] for k in sorted(groups))
            if len(out)==len(part):
                break
            part = out
        choices = [(len(b),i) for i,b in enumerate(part) if len(b)>1]
        if choices:
            _,i = min(choices)
            for u in part[i]:
                visit(part[:i]+[[u],[v for v in part[i] if v!=u]]+part[i+1:])
        else:
            p = tuple(b[0] for b in part)
            code = bytes(M[p[i]][p[j]] for i in range(n) for j in range(i,n))
            if best is None or code < best:
                best, leaves = code, [p]
            elif orders and code == best:
                leaves.append(p)
    visit([list(range(n))])
    return best, leaves

def grow(cores):
    out = {}
    for E in cores:
        n = max(max(e) for e in E)+1
        def put(deleted, added):
            F = tuple(sorted([e for k,e in enumerate(E) if k not in deleted]
                             + [edge(x,y) for x,y in added]))
            key,_ = canonical(F)
            out.setdefault(key,F)
        for i,(a,b) in enumerate(E):
            # One edge subdivided twice, with a second middle edge;
            # or a subdivided edge with a pendant looped vertex.
            put((i,), [(a,n),(n,n+1),(n,n+1),(n+1,b)])
            put((i,), [(a,n),(n,b),(n,n+1),(n+1,n+1)])
            for j in range(i):
                c,d = E[j]
                put((i,j), [(a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)])
    return tuple(out[k] for k in sorted(out))

def subdivisions(E):
    # A key gives the sorted numbers of inserted vertices on each parallel
    # edge group. A core automorphism permutes groups; reversing a loop
    # changes no key. Thus these are unlabelled pieces, not labelled samples.
    n = 1+max(max(e) for e in E)
    groups = sorted(set(E))
    mult = Counter(E)
    _, orders = canonical(E,True)
    move = set()
    for q in orders:
        f = dict(zip(orders[0],q))
        move.add(tuple(groups.index(edge(f[a],f[b])) for a,b in groups))
    opts = []
    for a,b in groups:
        L = mult[a,b]
        opts.append([t for t in combinations_with_replacement(range(6),L)
                     if sum(t)<=5 and (a!=b or min(t)>=2)
                     and t.count(0)<=1])
    seen = set()
    def visit(i,left,key):
        if i<len(groups):
            for t in opts[i]:
                cost = sum(t)
                if cost<=left:
                    yield from visit(i+1,left-cost,key+(t,))
            return
        if left or key in seen:
            return
        seen.update(tuple(key[j] for j in p) for p in move)
        v, F = n, []
        for (a,b),lengths in zip(groups,key):
            for l in lengths:
                path = (a,*range(v,v+l),b)
                F.extend(edge(x,y) for x,y in zip(path,path[1:]))
                v += l
        assert v==n+5 and len(set(F))==len(F) and all(a!=b for a,b in F)
        yield tuple(sorted(F))
    yield from visit(0,5,())
'''
(work/"generation.py").write_text(src)
exec(src)
start = time.monotonic()
cores = (((0,1),)*3, ((0,0),(0,1),(1,1)))
library = {5:[tuple(sorted((min(i,(i+1)%5),max(i,(i+1)%5)) for i in range(5)))]}
for n in (2,4,6,8):
    if n>2:
        cores = grow(cores)
    library[n+5] = [F for E in cores for F in subdivisions(E)]
    print("order", n+5, "connected cubic multigraph cores", len(cores),
          "distinct simple pieces", len(library[n+5]),
          "elapsed", round(time.monotonic()-start,1), flush=True)
    with (work/"library.pkl").open("wb") as f:
        pickle.dump(library,f)
with (work/"cores8.pkl").open("wb") as f:
    pickle.dump(cores,f)
atlas = [g for g in nx.graph_atlas_g() if len(g)==7 and nx.is_connected(g)
         and sorted(dict(g.degree()).values())==[2]*5+[3]*2]
assert all(sum(nx.is_isomorphic(nx.Graph(F),g) for F in library[7])==1 for g in atlas)
assert len(atlas)==len(library[7])==6
print("Cross-checked the 7-vertex layer against the atlas.")
```
