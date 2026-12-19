```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

# The missing 126 cases cannot be identified from their count. Obtain explicit
# larger disks instead by cutting the log's near-extremal icosahedron family at
# EVERY 7-cycle, including nonfacial cycles, after EVERY one-edge change to 1..5.
G = nx.icosahedral_graph()
def edge(u,v): return (min(u,v),max(u,v))
E = sorted(edge(u,v) for u,v in G.edges)
idx = {e:i for i,e in enumerate(E)}
L0 = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
planar,emb = nx.check_planarity(G)
assert planar and len(E)==len(L0)
faces, seen = [], set()
for u,v in emb.edges():
    if (u,v) not in seen: faces.append(emb.traverse_face(u,v,seen))
incident = {e:[] for e in E}
for i,f in enumerate(faces):
    for j,u in enumerate(f): incident[edge(u,f[j-1])].append(i)
assert len(faces)==20 and all(len(fs)==2 for fs in incident.values())

cycles=[]
def dfs(path):
    u=path[-1]
    if len(path)>=3 and path[0] in G[u] and path[1]<u:
        cycles.append(tuple(path))
    if len(path)<7:
        for v in G[u]:
            if v>path[0] and v not in path: dfs(path+[v])
for u in G: dfs([u])
CE=[tuple(idx[edge(u,c[(i+1)%len(c)])] for i,u in enumerate(c)) for c in cycles]
inc=np.zeros((len(CE),30),dtype=np.int16)
for i,es in enumerate(CE): inc[i,list(es)]=1
base=inc@np.array(L0,dtype=np.int16)

def sides(ic):
    seam=set(CE[ic])
    dual=nx.Graph()
    dual.add_nodes_from(range(20))
    for j,e in enumerate(E):
        if j not in seam: dual.add_edge(*incident[e])
    parts=list(nx.connected_components(dual))
    assert len(parts)==2
    return [tuple(j for j,e in enumerate(E) if j not in seam and incident[e][0] in part)
            for part in parts]

def side_key(ic,side,L):
    c=cycles[ic]
    labels={}
    p=0
    for u,j in zip(c,CE[ic]):
        labels[u]=p
        p+=L[j]
    assert p==7
    return tuple(sorted((*edge(labels.get(E[j][0],7+E[j][0]),
                               labels.get(E[j][1],7+E[j][1])),L[j]) for j in side))

profiles=[(-1,0)]+[(j,v) for j in range(30) for v in range(1,6) if v!=L0[j]]
cache={}
keys={}
cuts=eligible=0
for j,v in profiles:
    L=list(L0)
    lengths=base
    if j>=0:
        L[j]=v
        lengths=base+(v-L0[j])*inc[:,j]
    if np.any((lengths<7)&(lengths%2==1)): continue
    eligible+=1
    for ic0 in np.flatnonzero(lengths==7):
        ic=int(ic0)
        if ic not in cache: cache[ic]=sides(ic)
        cuts+=1
        for t,side in enumerate(cache[ic]):
            k=side_key(ic,side,L)
            keys.setdefault(k,(j,v,cycles[ic],t))
print("profiles / eligible / 7-cycle occurrences / distinct labeled disk path lists:",
      len(profiles),eligible,cuts,len(keys),flush=True)

P=[sum(1<<j for j in t) for t in combinations(range(5),2)]
def act(m,s,r):
    return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)
laws=sorted({tuple(sorted(act(m,s,r) for m in law))
             for law in [(5,41,42,82,84),(9,37,42,82,84)]
             for s in (-1,1) for r in range(7)})
fixed=[[P.index(sum(1<<j for j,m in enumerate(law) if m>>i&1)) for i in range(7)]
       for law in laws]
walk=np.array([[not(a&b) for b in P] for a in P],dtype=bool)
reach={1:walk}
for i in range(2,6): reach[i]=reach[i-1]@walk
assert reach[4].all() and reach[5].all()
def var(u,a): return 1+10*u+a

def extensions(paths):
    nodes=sorted(set(range(7))|{u for e in paths for u in e[:2]})
    with Minisat22() as sat:
        for u in nodes:
            xs=[var(u,a) for a in range(10)]
            sat.add_clause(xs)
            for x,y in combinations(xs,2): sat.add_clause([-x,-y])
        for u,v,l in paths:
            for a,b in zip(*np.nonzero(~reach[l])):
                sat.add_clause([-var(u,int(a)),-var(v,int(b))])
        mask=0
        for j,f in enumerate(fixed):
            if sat.solve(assumptions=[var(i,a) for i,a in enumerate(f)]):
                sol=set(sat.get_model())
                x={u:next(a for a in range(10) if var(u,a) in sol) for u in nodes}
                assert all(x[i]==a for i,a in enumerate(f))
                assert all(reach[l][x[u],x[v]] for u,v,l in paths)
                mask|=1<<j
        return mask

# Length-4 and length-5 private paths impose no endpoint constraint.
memo={}
hist=Counter()
representatives={}
hubhist=Counter()
for paths,source in keys.items():
    core=tuple(e for e in paths if e[2]<4)
    if core not in memo: memo[core]=extensions(core)
    mask=memo[core]
    hist[mask]+=1
    hubhist[len({u for e in paths for u in e[:2] if u>=7})]+=1
    representatives.setdefault(mask,(source,paths))
print("interior original vertices per disk:",sorted(hubhist.items()))
print("distinct effective systems solved:",len(memo),"extension masks:",sorted(hist.items()))
for m,(source,paths) in representatives.items():
    if m!=(1<<14)-1: print("nonuniversal mask, source, paths:",m,source,paths)

perms=[]
for s in (-1,1):
    for r in range(7):
        perms.append([laws.index(tuple(sorted(act(m,s,r) for m in law))) for law in laws])
allpairs=miss=0
for a,na in hist.items():
    for b,nb in hist.items():
        for p in perms:
            moved=sum(1<<p[i] for i in range(14) if b>>i&1)
            allpairs+=na*nb
            if not (a&moved): miss+=na*nb
print("ordered disk-path-list pairs with twist / no shared labeled (5:2) coloring:",
      allpairs,miss,flush=True)
```
