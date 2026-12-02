```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="heavy12_"))
src = r'''
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
import numpy as np

def rooted(g, v, p):
    return "(" + "".join(sorted(rooted(g,w,v) for w in g[v] if w != p)) + ")"

def trees(n):
    types = {}
    for g in nx.nonisomorphic_trees(n):
        col = nx.bipartite.color(g)
        for side in (0,1):
            X = sorted(v for v in g if col[v] == side)
            key = min(rooted(g,v,-1) for v in X)
            types.setdefault(key, (g,X))
    return sorted(types.items())

def forests():
    out = []
    for p,q in [(8,6),(7,7)]:
        for i,(ki,(g,A)) in enumerate(trees(p)):
            for j,(kj,(h,B)) in enumerate(trees(q)):
                if (p == q and j < i) or len(A)+len(B) != 7:
                    continue
                X = A + [p+b for b in B]
                Y = sorted(set(range(14))-set(X))
                H = nx.Graph()
                H.add_nodes_from((v,{"x":v<7}) for v in range(14))
                order = X+Y
                for f,off in [(g,0),(h,p)]:
                    H.add_edges_from((order.index(u+off),order.index(v+off)) for u,v in f.edges)
                edges = sorted((max(u,v),min(u,v)) for u,v in H.edges)
                assert len(edges) == 12 and all(y>=7>x for y,x in edges)
                # Charge at a tail = |R|-1, at a head = |L|-1.
                # Incident charges sum to <=9 (fragment disjointness and four neighbors);
                # a leaf has cap 8: charge 9 forces a second heavy arc on the two-vertex side.
                cap = {v:9-int(H.degree(v)==1) for v in H}
                reason = "eligible"
                if any(sum(cap[v] for v in C)<10*(len(C)-1) for C in nx.connected_components(H)):
                    reason = "component capacity"
                elif max(dict(H.degree()).values())>4:
                    reason = "high degree >4"
                intervals = []
                for y,x in edges:
                    H.remove_edge(y,x)
                    P = nx.node_connected_component(H,y)
                    Q = nx.node_connected_component(H,x)
                    H.add_edge(y,x)
                    tmax = sum(cap[v] for v in P)-10*(len(P)-1)
                    hmax = sum(cap[v] for v in Q)-10*(len(Q)-1)
                    intervals.append((1+max(1,10-hmax),1+min(9,tmax)))
                if reason=="eligible" and any(l>r for l,r in intervals):
                    reason = "edge capacity"
                out.append((p,ki,kj,H,edges,intervals,reason))
    return out

def pack(a,b,c,N,d,e):
    return ((((a*7+b)*7+c)*128+N)*7+d)*7+e

def layouts():
    data = [(a,b,c,sum(1<<j for j in T),d,e)
            for a in range(7)
            for b,c in combinations([i for i in range(7) if i!=a],2)
            for T in combinations(range(7),3)
            for d,e in permutations(range(7),2)]
    a,b,c,N,d,e = np.array(data,dtype=np.int32).T
    key = pack(a,b,c,N,d,e)
    idx = np.argsort(key)
    return tuple(np.ascontiguousarray(v[idx]) for v in (a,b,c,N,d,e,key))

def orbit_reps(H, D):
    # Orbits of interfaces on a fixed colored forest are the same pair-orbits
    # as forests modulo the stabilizer of a fixed interface of that type.
    a,b,c,N,d,e,key = D
    group = nx.isomorphism.GraphMatcher(H,H,node_match=lambda l,r:l["x"]==r["x"])
    ids = np.arange(len(a),dtype=np.int32)
    stab = np.ones(len(a),dtype=np.int32)
    size = 0
    for m in group.isomorphisms_iter():
        size += 1
        if all(m[i]==i for i in range(14)):
            continue
        px = np.array([m[i] for i in range(7)],dtype=np.int32)
        py = np.array([m[i+7]-7 for i in range(7)],dtype=np.int32)
        pm = np.array([sum(1<<int(py[j]) for j in range(7) if s>>j&1) for s in range(128)],dtype=np.int32)
        v,w = px[b[ids]],px[c[ids]]
        f,g = py[d[ids]],py[e[ids]]
        k = pack(px[a[ids]],np.minimum(v,w),np.maximum(v,w),pm[N[ids]],np.where(v<w,f,g),np.where(v<w,g,f))
        old = key[ids]
        stab[ids] += k==old
        ids = ids[k>=old]
    assert np.all(size%stab[ids]==0)
    return ids,size//stab[ids],size
'''
(work/"catalog.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from catalog import *
import hashlib

F=forests()
D=layouts()
a,b,c,N,d,e,key=D
typ=((N>>d)&1)+((N>>e)&1)
full=np.bincount(typ,minlength=3)
assert len(key)==len(np.unique(key))==154350
print("workspace",work)
print("layouts by overlap",full.tolist())
print("colored forest shapes by split and bound",sorted(Counter((f[0],f[-1]) for f in F).items()))
totals=Counter()
sha=hashlib.sha256()
for i,(p,ki,kj,H,E,intervals,reason) in enumerate(F):
    if reason!="eligible":
        continue
    ids,weight,aut=orbit_reps(H,D)
    count=np.bincount(typ[ids],minlength=3)
    labelled=np.zeros(3,dtype=np.int64)
    np.add.at(labelled,typ[ids],weight)
    assert np.array_equal(labelled,full)
    np.savez_compressed(work/f"orb{i}.npz",ids=ids,weight=weight)
    for t,n in enumerate(count):
        totals[p,t]+=int(n)
    sha.update(repr((p,ki,kj,E,intervals)).encode())
    sha.update(np.column_stack((key[ids],weight)).astype("<i4").tobytes())
    print("forest",i,"split",p,14-p,"aut",aut,"orbits",count.tolist(),
          "R-size domains",sorted(Counter(intervals).items()))
print("pair-orbits by (larger order,overlap)",sorted(totals.items()))
print("catalog digest",sha.hexdigest())
```
