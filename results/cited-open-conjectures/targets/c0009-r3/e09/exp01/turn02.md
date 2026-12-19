```python
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations
import json, subprocess, time

w = Path("/home/runner/work/_temp/w/p10triangle-bbjzktrt")
jobs = [tuple(map(int, s.split())) for s in (w/"jobs").read_text().splitlines()]
for r,h in jobs:
    if r != 5:
        continue
    start = time.monotonic()
    with (w/f"{r}-{h}.raw").open("w") as out:
        p = subprocess.run([str(w/"enum"),str(r),str(h)], stdout=out,
                           stderr=subprocess.PIPE, text=True, check=True, timeout=160)
    print(r,h,p.stderr.strip(),"seconds",round(time.monotonic()-start,2),flush=True)

def unpack(row):
    r,h,*v = row
    q = 13-r
    A,B = v[:q],v[q:]
    g = [0]*22
    def add(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for bit,(i,j) in enumerate((i,j) for i in range(r) for j in range(i)):
        if h>>bit&1:
            add(i,j)
    for i,t in enumerate(v,r):
        for x in range(r):
            if t>>x&1:
                add(i,x)
    for i,s in enumerate(A,r):
        for j,t in enumerate(B,r+q):
            if not s&t:
                add(i,j)
    return g

def canonical(g):
    # Equal open neighborhoods are false twins. Canonically label the
    # quotient, retaining multiplicities, by refinement and individualization.
    rows = list(dict.fromkeys(g))
    rep = [g.index(t) for t in rows]
    n = len(rows)
    weights = [g.count(t) for t in rows]
    adj = [sum(1<<j for j in range(n) if t>>rep[j]&1) for t in rows]
    def visit(P):
        while True:
            masks = [sum(1<<i for i in cell) for cell in P]
            Q = []
            for cell in P:
                buckets = defaultdict(list)
                for i in cell:
                    buckets[tuple((adj[i]&S).bit_count() for S in masks)].append(i)
                Q.extend(buckets[k] for k in sorted(buckets))
            if len(Q)==len(P):
                break
            P=Q
        if len(P)==n:
            perm=[cell[0] for cell in P]
            return tuple(weights[i] for i in perm),tuple(
                sum(1<<j for j,v in enumerate(perm) if adj[i]>>v&1) for i in perm)
        _,k=min((len(cell),k) for k,cell in enumerate(P) if len(cell)>1)
        return min(visit(P[:k]+[[v],[i for i in P[k] if i!=v]]+P[k+1:]) for v in P[k])
    return visit([[i for i in range(n) if weights[i]==t] for t in sorted(set(weights))])

graphs = {}
by_branch = {}
for r,h in jobs:
    keys=set()
    with (w/f"{r}-{h}.raw").open() as f:
        for line in f:
            g=unpack(list(map(int,line.split())))
            key=canonical(g)
            keys.add(key)
            if key not in graphs:
                m=sum(t.bit_count() for t in g)//2
                assert 91<=m<=99 and max(t.bit_count() for t in g)<=9
                assert all(not(g[i]>>j&1) or not(g[i]&g[j]) for i,j in combinations(range(22),2))
                graphs[key]=(r,m)
    by_branch[r,h]=len(keys)
    print("distinct within branch",r,h,len(keys),"cumulative",len(graphs),flush=True)
items = sorted((r,m,wt,adj) for (wt,adj),(r,m) in graphs.items())
(w/"census.json").write_text(json.dumps(items))
print("total",len(items),"by (r,m)",sorted(Counter((r,m) for r,m,wt,adj in items).items()))
print("quotient sizes",sorted(Counter(len(wt) for r,m,wt,adj in items).items()))
print("first five (r,blue edges,twin multiplicities,quotient adjacency masks)",items[:5])
```
