```python
import itertools as it
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Independent audit of the first locally feasible 17-shore reported to have
# disjoint tables. Use actual endpoint colours, not forbidden-colour boxes.
B = nx.Graph()
B.add_edges_from([(0,12),(12,13),(13,14),(14,0),(0,11),(1,10),(1,11),
                  (1,15),(15,11),(2,9),(2,10),(2,16),(16,10),(3,7),
                  (3,8),(3,9),(4,5),(4,6),(4,9),(5,7),(5,8),(6,7),(6,8)])
P = tuple(range(12,17))
small = [g for g in nx.graph_atlas_g() if len(g)==7 and nx.is_connected(g)
         and sorted(dict(g.degree()).values())==[2]*5+[3]*2]
assert len(small)==6
pairs = list(it.permutations(range(4),2))
pd = {v:i for i,v in enumerate(pairs)}
perms=list(it.permutations(range(5)))
rows=np.array(list(it.product(range(12),repeat=5)),dtype=np.int32)
powers=np.array([12**i for i in reversed(range(5))],dtype=np.int32)
canon=np.arange(len(rows),dtype=np.int32)
for p in it.permutations(range(4)):
    ren=np.array([pd[p[x],p[y]] for x,y in pairs],dtype=np.int32)
    np.minimum(canon,ren[rows]@powers,out=canon)
reps,orbit=np.unique(canon,return_inverse=True)
assert len(reps)==10376
rr=rows[reps]
sw=np.array([pd[y,x] for x,y in pairs],dtype=np.int32)
opposite=np.stack([orbit[sw[rr[:,p]]@powers] for p in perms])
def table(g,ports):
    verts=set(g)
    nbs={v:tuple(g[v]) for v in verts}
    earlier=set(); order=[]
    while len(earlier)<len(g):
        v=max(verts-earlier,key=lambda x:(sum(100 for y in nbs[x] if y in earlier)
              +sum((0,23,310)[len(earlier.intersection(nbs[y]))] for y in nbs[x] if len(nbs[y])==3),-x))
        edges=[y for y in nbs[v] if y in earlier]
        trips=[tuple(earlier.intersection(nbs[y])) for y in nbs[v]
               if len(nbs[y])==3 and len(earlier.intersection(nbs[y]))==2]
        order.append((v,edges,trips));earlier.add(v)
    out=set(); c={}; leaves=0
    def dfs(k,used):
        nonlocal leaves
        if k==len(order):
            leaves+=1; choices=[]
            for v in ports:
                a,b=(c[y] for y in nbs[v]); x=c[v]
                choices.append([pd[x,e] for e in range(4) if x!=e and len({a,b,e})==2])
            for ds in it.product(*choices):
                h=0
                for d in ds:h=12*h+d
                out.add(int(orbit[h]))
            return
        v,edges,trips=order[k]
        for x in range(min(used+1,4)):
            if any(c[y]==x for y in edges) or any(len({c[a],c[b],x})!=2 for a,b in trips):continue
            c[v]=x;dfs(k+1,max(used,x+1))
        c.pop(v,None)
    dfs(0,0)
    a=np.zeros(len(reps),dtype=bool)
    a[list(out)]=True
    return a,leaves

# Replace the seven-vertex component beyond bridge 2--9 by a five-vertex
# one-pole: K4 with a single edge 3--4 subdivided at 9.
D=B.copy()
D.remove_nodes_from(range(3,10))
D.add_edges_from([(3,5),(3,6),(4,5),(4,6),(5,6),(3,9),(4,9),(2,9)])
tb,lb=table(B,P);td,ld=table(D,P)
print("B and reduced B: internal leaves, table lengths, symmetric difference",
      lb,ld,int(tb.sum()),int(td.sum()),int((tb^td).sum()),flush=True)
def exact(n,edges):
    adj=[[] for _ in range(n)]
    def var(a,b):
        x,y=sorted((a,b));assert x!=y
        return 1+x+y*(y-1)//2
    cs=[]
    for a,b in edges:
        adj[a].append(b);adj[b].append(a);cs.append([-var(a,b)])
    for a,b,c in it.combinations(range(n),3):
        x,y,z=var(a,b),var(a,c),var(b,c)
        cs.extend([[-x,-y,z],[-x,y,-z],[x,-y,-z]])
    for ns in adj:
        if len(ns)!=3:continue
        vs=[var(a,b) for a,b in it.combinations(ns,2)]
        cs.append(vs);cs.extend([-a,-b] for a,b in it.combinations(vs,2))
    with Solver(name='g4',bootstrap_with=cs) as s:
        if not s.solve():return None
        m=set(s.get_model())
        col=[min([i]+[j for j in range(i) if var(i,j) in m]) for i in range(n)]
        assert all(col[a]!=col[b] for a,b in edges)
        assert all(len({col[a] for a in ns})==2 for ns in adj if len(ns)==3)
        return col
print("unrestricted local B",exact(17,list(B.edges())),flush=True)
for C in small:
    pc=tuple(v for v in sorted(C) if C.degree(v)==2)
    tc,lc=table(C,pc)
    sizes=tb[opposite[:,tc]].sum(axis=1)
    fails=np.flatnonzero(sizes==0)
    sat=0
    for j in fails:
        ed=list(B.edges())+[(a+17,b+17) for a,b in C.edges()]+[(P[perms[j][i]],pc[i]+17) for i in range(5)]
        col=exact(24,ed);sat+=col is not None
        if col is not None:print("WITNESS",ed,col,perms[j],flush=True);break
    print("C",sorted(C.edges()),"rows",int(tc.sum()),"intersection range",int(sizes.min()),int(sizes.max()),
          "disjoint orders",len(fails),"unrestricted SAT",sat,flush=True)
```
