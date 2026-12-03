```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="spoke14-", dir=".")).resolve()
(work / "spokes.py").write_text(r'''
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Minisat22

F = [x.split() for x in (
    "019 089 126 167 179 236 345 356 789",
    "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")]
EX = [{"089","789"},{"01c","1bc"}]
@lru_cache(None)
def types(a,b):
    return tuple((s,lo,lo+(b if rev else a),lo+a+b,rev,-1)
                 for s in range(2) for lo in range(8-a-b) for rev in range(2))
def name(t):
    s,lo,h,hi,r,j=t
    return f"{'LR'[s]}{lo}{h}{hi}{'-' if r else '+'}" + ("" if j<0 else ":"+F[s][j])
def edge(a,b):
    return (a,b) if a<b else (b,a)
@lru_cache(None)
def tile(t):
    s,lo,h,hi,r,j=t
    p,q=tuple(range(h,lo-1,-1)),tuple(range(h,hi+1))
    if r: p,q=q,p
    faces=[]; n=(10,13)[s]
    for k,f in enumerate(F[s]):
        a,b,c=(int(z,16) for z in f)
        if (f not in EX[s]) ^ (k==j):
            faces.extend(((a,b,n),(b,c,n),(c,a,n))); n+=1
        else:
            faces.append((a,b,c))
    inc=Counter(edge(a,b) for f in faces for a,b in combinations(f,2))
    assert all(inc[edge(u,v)]==1 for w in (p,q) for u,v in zip(w,w[1:]))
    adj=[set() for _ in range(n)]
    for a,b in inc: adj[a].add(b); adj[b].add(a)
    return p,q,faces,adj
def build(ts):
    tiles=[tile(t) for t in ts]
    lengths=[len(x[0])-1 for x in tiles]
    assert len(ts)>=3 and all(len(x[1])-1==lengths[(i+1)%len(ts)] for i,x in enumerate(tiles))
    n=1; spokes=[]
    for a in lengths:
        spokes.append((0,*range(n,n+a))); n+=a
    seams=Counter(edge(u,v) for w in spokes for u,v in zip(w,w[1:]))
    used=set(); maps=[]; inc=Counter()
    for i,(p,q,faces,adj) in enumerate(tiles):
        d=dict(zip(p,spokes[i])); d.update(zip(q,spokes[(i+1)%len(ts)]))
        for v in range(len(adj)):
            if v not in d: d[v]=n; n+=1
        m=tuple(d[v] for v in range(len(adj)))
        assert len(set(m))==len(m)
        es={edge(m[u],m[v]) for u,ns in enumerate(adj) for v in ns if u<v}
        if any(e not in seams for e in used&es): return None
        used.update(es); maps.append(m)
        inc.update(edge(m[u],m[v]) for f in faces for u,v in combinations(f,2))
    boundary=Counter(v for e,z in inc.items() if z==1 for v in e)
    assert max(inc.values())==2 and set(boundary.values())=={2}
    assert n-len(used)+sum(len(x[2]) for x in tiles)==1
    adj=[set() for _ in range(n)]
    for u,v in used: adj[u].add(v); adj[v].add(u)
    return adj,spokes,tiles,maps
def cnf(adj):
    color=lambda v,c: 1+4*v+c
    C=range(4); clauses=[]
    for v,ns in enumerate(adj):
        clauses.append([color(v,c) for c in C])
        clauses.extend([-color(v,i),-color(v,j)] for i,j in combinations(C,2))
        t=min(3,len(ns))
        if t:
            for S in combinations(C,t-1):
                clauses.append([color(u,c) for u in ns for c in C if c not in S])
    return clauses
@lru_cache(None)
def words(n):
    w=[(0,)]
    for _ in range(1,n): w=[x+(y,) for x in w for y in range(min(3,max(x)+1)+1)]
    return tuple(w)
def verify(G,colors):
    adj,spokes,tiles,maps=G
    joined=[0]*len(adj)
    for i,((p,q,_,local),m) in enumerate(zip(tiles,maps)):
        # Both spoke words and their open-neighbor masks use the global palette.
        rows=[]
        for path in (p,q):
            word=tuple(colors[m[v]] for v in path)
            masks=tuple(sum(1<<c for c in {colors[m[u]] for u in local[v]}) for v in path)
            rows.append((word,masks))
        for j,(word,masks) in enumerate(rows):
            path=spokes[(i+j)%len(tiles)]
            assert word==tuple(colors[v] for v in path)
            for v,mask in zip(path,masks): joined[v]|=mask
    for v,ns in enumerate(adj):
        mask=sum(1<<c for c in {colors[u] for u in ns})
        if joined[v]: assert joined[v]==mask
        assert mask.bit_count()>=min(3,len(ns))
def returns(G):
    adj,spokes,_,_=G; ret=[]; witness=None
    with Minisat22(bootstrap_with=cnf(adj)) as sat:
        for w in words(len(spokes[0])):
            if sat.solve(assumptions=[1+4*v+c for v,c in zip(spokes[0],w)]):
                ret.append(w)
                model=sat.get_model()
                colors=tuple(next(c for c in range(4) if model[4*v+c]>0) for v in range(len(adj)))
                verify(G,colors)
                if witness is None: witness=colors
    return ret,witness
''')
print("Reusable experiment directory:", work, flush=True)
sys.path.insert(0,str(work))
from spokes import *
for lengths in [(3,3,3),(3,4,3,4),(4,3,4,3)]:
    choices=[types(a,b) for a,b in zip(lengths,lengths[1:]+lengths[:1])]
    hist=Counter(); rejected=0; best=None; orders=set()
    for ts in product(*choices):
        G=build(ts)
        if G is None: rejected+=1; continue
        ret,witness=returns(G)
        hist[len(ret)]+=1; orders.add(len(G[0]))
        if best is None or len(ret)<best[0]:
            best=(len(ret),tuple(map(name,ts)),["".join(map(str,w)) for w in ret],
                  None if witness is None else ["".join(str(witness[v]) for v in m) for m in G[3]])
        if not ret:
            print("ZERO",best,flush=True)
            raise SystemExit
    print("spoke lengths",lengths,"nonsimple",rejected,"orders",sorted(orders),
          "return histogram (canonical hub-out word)",sorted(hist.items()),
          "first minimum: count, tiles, words, local colorings including guards",best,flush=True)
```
