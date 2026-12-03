```python
from collections import Counter
from itertools import combinations
from pathlib import Path
import pickle
import tempfile
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="fourlight-"))
profiles = [(7, 8, 4, 12), (7, 8, 4, 13), (6, 9, 4, 13)]
shapes = {
    "path": ((0, 0), (0, 1), (1, 1), (2, 2)),
    "tail-fork": ((0, 0), (0, 1), (1, 2), (2, 3)),
    "head-fork": ((0, 0), (1, 0), (2, 1), (3, 2)),
    "matching": ((0, 0), (1, 1), (2, 2), (3, 3)),
}
for p, q in [(7, 8), (6, 9)]:
    counts = Counter()
    for E in combinations(range(p*q), 4):
        rows = [e//q for e in E]
        cols = [e%q for e in E]
        a, b = len(set(rows)), len(set(cols))
        if (a, b) == (4, 4):
            counts["matching"] += 1
        elif (a, b) == (3, 4):
            counts["tail-fork"] += 1
        elif (a, b) == (4, 3):
            counts["head-fork"] += 1
        elif (a, b) == (3, 3) and any(rows.count(i)==cols.count(j)==2 for i,j in zip(rows,cols)):
            counts["path"] += 1
    print("labeled light placements", p, q, dict(counts), flush=True)

def rooted(T, P, v, parent):
    return ("p" if v in P else "q") + "(" + "".join(sorted(
        rooted(T, P, u, v) for u in T[v] if u != parent)) + ")"

# Each entry is (number of P, number of Q, heavy edges as local (P,Q) pairs).
trees = [(1, 0, ()), (0, 1, ())]
seen = set()
for m in range(2, 10):
    for T in nx.nonisomorphic_trees(m):
        if m + sum(d == 1 for _, d in T.degree()) > 11:
            continue
        colors = nx.bipartite.color(T)
        for side in range(2):
            P = sorted(v for v in T if colors[v] == side)
            Q = sorted(set(T)-set(P))
            if max(len(P), len(Q)) > 5:
                continue
            key = min(rooted(T, set(P), v, None) for v in T)
            if key in seen:
                continue
            seen.add(key)
            E = tuple((i, j) for i, v in enumerate(P) for j, u in enumerate(Q) if T.has_edge(v,u))
            trees.append((len(P), len(Q), E))
trees.sort()

def forests(p, q, components, start=0):
    if components == 0:
        if p == q == 0:
            yield ()
        return
    if not components <= p+q <= 9*components or max(p,q)>5*components:
        return
    for i in range(start,len(trees)):
        a,b,E = trees[i]
        if a<=p and b<=q:
            for rest in forests(p-a,q-b,components-1,i):
                yield (i,)+rest

def packed(p, q, E):
    # E uses global IDs (tail in Q, head in P); each edge has |X|+|Y|=13.
    inc = [[i for i,e in enumerate(E) if v in e] for v in range(15)]
    d = list(map(len, inc))
    if (sum(max(0,z-4) for z in d[:p]) > len(E)-4-p or
        sum(max(0,z-4) for z in d[p:]) > len(E)-4-q):
        return "degree", None
    lo = [2+int(d[u]==1) for u,v in E]
    hi = [11-int(d[v]==1) for u,v in E]
    while True:
        old = lo[:], hi[:]
        for v, I in enumerate(inc):
            cap = 14-max(0,4-d[v])
            if v<p:
                rem = cap-sum(lo[i] for i in I)
                for i in I:
                    hi[i] = min(hi[i],lo[i]+rem)
            else:
                rem = cap-sum(13-hi[i] for i in I)
                for i in I:
                    lo[i] = max(lo[i],hi[i]-rem)
        if any(a>b for a,b in zip(lo,hi)):
            return "packing", None
        if old==(lo,hi):
            return "pass", (lo,hi)

cases = {}
for p,q,l,h in profiles:
    stat = Counter()
    out = []
    for F in forests(p,q,15-h):
        a,b,E = 0,p,[]
        for i in F:
            np_,nq_,edges = trees[i]
            E.extend((b+y,a+x) for x,y in edges)
            a,b = a+np_, b+nq_
        assert (a,b,len(E))==(p,15,h)
        status, bounds = packed(p,q,E)
        stat[status] += 1
        if bounds:
            out.append((tuple(E),*bounds))
    cases[p,q,l,h] = out
    print("heavy forest classes", (p,q,l,h), "total",sum(stat.values()),dict(stat),flush=True)

with (work/"forest.pkl").open("xb") as f:
    pickle.dump((cases,shapes),f)
print("WORK",work,flush=True)
```
