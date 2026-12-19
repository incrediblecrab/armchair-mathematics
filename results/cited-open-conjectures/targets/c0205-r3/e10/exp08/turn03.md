```python
from itertools import permutations, product, combinations
from collections import Counter
import networkx as nx

rows_list = [
    [268,100,1048,21,98,4162,35,14337,1539,1164,2824,12432,10384,864],
    [140,97,280,21,98,578,42,14337,5123,3332,780,12432,10384,1632],
]
T = [(8,0),(9,2),(10,3)]
P = list(permutations(range(4)))
der = [p for p in P if all(i!=j for i,j in enumerate(p))]
def conj(p,g):
    r = [0]*4
    for i in range(4):
        r[g[i]]=g[p[i]]
    return tuple(r)
orbits={}
for t in product(der,repeat=3):
    rep=min(tuple(conj(p,g) for p in t) for g in P)
    orbits[rep]=orbits.get(rep,0)+1
print("simultaneous sheet-relabeling orbit sizes",sorted(Counter(orbits.values()).items()))

n=56
seps=[s for k in range(3) for s in combinations(range(n),k)]
allbits=(1<<len(seps))-1
live=[sum(1<<j for j,s in enumerate(seps) if v not in s) for v in range(n)]
roots=[]
left=allbits
for mask in live:
    roots.append(left&mask)
    left &= ~mask
assert not left and len(seps)==1597

def failures(adj):
    # Bit j tracks reachability when deleting seps[j].
    seen=roots[:]
    while True:
        changed=False
        for v,neigh in enumerate(adj):
            x=seen[v]
            for w in neigh:
                x |= seen[w]
            x &= live[v]
            if x!=seen[v]:
                seen[v]=x
                changed=True
        if not changed:
            break
    bad=0
    for a,b in zip(live,seen):
        bad |= a^b
    return bad

for rows in rows_list:
    base=[(u,v) for u,row in enumerate(rows) for v in range(14) if row>>v&1]
    H={(u,v) for u,v in base if u>=7 and v<7}
    extra=next(e for e in [(9,3),(10,2)] if e in H)
    assert len(base)==49 and len(H)==10
    hist=Counter()
    failhist=Counter()
    best=-1
    for ps,mult in sorted(orbits.items()):
        sw=dict(zip(T,ps))
        out=[[] for _ in range(n)]
        inc=[[] for _ in range(n)]
        heavy=[]
        for i in range(4):
            for u,v in base:
                j=sw[(u,v)][i] if (u,v) in sw else i
                x,y=14*i+u,14*j+v
                out[x].append(y)
                inc[y].append(x)
                if (u,v) in H:
                    heavy.append((x,y))
        bad=failures(out)|failures(inc)
        if bad:
            failhist[bad.bit_count()]+=mult
            continue
        cert={}
        for x,y in heavy:
            out[x].remove(y)
            inc[y].remove(x)
            bad=failures(out)|failures(inc)
            if bad:
                s=seps[(bad&-bad).bit_length()-1]
                todo=[x]
                reach={x}
                while todo:
                    for w in out[todo.pop()]:
                        if w not in reach and w not in s:
                            reach.add(w)
                            todo.append(w)
                assert y not in reach
                cert[x,y]=s
            out[x].append(y)
            inc[y].append(x)
        assert all((u%14,v%14) in {*T,(7,0),(8,1),extra} for u,v in cert)
        hist[len(cert)]+=mult
        if len(cert)>best:
            best=len(cert)
            bestdata=ps,cert,[v[:] for v in out]
    print("extra",extra,"failed deletion-count histogram among nonstrong lifts",sorted(failhist.items()),
          "critical-heavy histogram among strong lifts",sorted(hist.items()),flush=True)
    assert sum(hist.values())+sum(failhist.values())==729
    if best<0:
        continue
    ps,cert,out=bestdata
    print("best permutations (image tuples)",ps,"critical total",156+best,"/196",
          "separators for critical copies of extra",
          [(e,s) for e,s in sorted(cert.items()) if (e[0]%14,e[1]%14)==extra])
    G=nx.DiGraph()
    G.add_edges_from((u,v) for u,vs in enumerate(out) for v in vs)
    G.remove_edge(11,4)
    paths=list(nx.node_disjoint_paths(G,11,4))
    assert len(paths)>=3
    print("three disjoint bypasses of unswitched 11->4",paths[:3],flush=True)
```
