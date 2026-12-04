```python
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ei[tuple(sorted((u,v)))]
def cycles():
    def visit(path):
        u, root = path[-1], path[0]
        if len(path) >= 3 and root in G[u] and path[1] < u:
            yield tuple(edge(a,b) for a,b in zip(path,path[1:]+path[:1]))
        for v in G[u]:
            if v > root and v not in path:
                yield from visit(path+[v])
    for v in sorted(G):
        yield from visit([v])
C = list(cycles())
auts = [[edge(f[u],f[v]) for u,v in E]
        for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
seen = set()
reps = []
for c in C:
    if tuple(sorted(c)) not in seen:
        orbit = {tuple(sorted(f[i] for i in c)) for f in auts}
        seen.update(orbit)
        reps.append((c,len(orbit)))
assert len(seen)==len(C)
@lru_cache(None)
def patterns(s):
    out=[]
    def visit(prefix,rem):
        if len(prefix)==s:
            L=s+sum(prefix)
            if L>=9 and L%2 and prefix.count(0)<=8:
                out.append(tuple(prefix))
            return
        for x in range(rem+1):
            visit(prefix+[x],rem-x)
    visit([],4)
    return out
print("s, labeled cycles, cycle orbits, eligible-length signed patterns/cycle, labeled witnesses (at most eight units on cycle)")
for s in range(5,13):
    cc=[z for c,z in reps if len(c)==s]
    print(s,sum(cc),len(cc),len(patterns(s)),sum(cc)*len(patterns(s)))
print("record diagnostics: units, minimum original odd length incl. parallel pair, minimum proper residual, violating signed cycles by (s,L)")
for rec in ["332111344344331323434123411142","123421144244123221424442324443"]:
    p=list(map(int,rec))
    bad=Counter()
    best=(99,None)
    for c in C:
        d0,d1=0,10000
        for i in c:
            a,b=2*p[i],9-2*p[i]
            d0,d1=min(d0+a,d1+b),min(d1+a,d0+b)
        val=d1-len(c)
        if val<best[0]: best=(val,(c,d1))
        if val<5:
            for pat in patterns(len(c)):
                if all(x+1 in (2*p[i],9-2*p[i]) for i,x in zip(c,pat)):
                    bad[len(c),len(c)+sum(pat)]+=1
    print(rec,p.count(4),min([9]+[L for s,L in bad]),best,dict(sorted(bad.items())))
```

