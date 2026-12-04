```python
import itertools as it
from collections import defaultdict, Counter
import networkx as nx
import shutil

def stack_test(k):
    B, M, g = k+1, 2*k+1, 2*k+3
    faces = list(it.combinations(range(4),3))
    edges = list(it.combinations(range(4),2))
    fe = [tuple(edges.index(e) for e in it.combinations(f,2)) for f in faces]
    labels = list(it.product(range(1,B+1),repeat=3))
    def eligible(q):
        a,b,c = (2*i for i in q)
        return max(a,b,c)*2 <= a+b+c <= 2*g
    masks = [i for i in range(1<<M) if i.bit_count()==k]
    def typ(a,b,c):
        return ((a^b).bit_count()//2,(a^c).bit_count()//2,
                (b^c).bit_count()//2,(a&b&c).bit_count())
    quads = set()
    for b,c,d in it.product(masks,repeat=3):
        v = (masks[0],b,c,d)
        quads.add(tuple(typ(*(v[i] for i in f)) for f in faces))
    ts = sorted({r for q in quads for r in q})
    idx = {t:i for i,t in enumerate(ts)}
    good = {q:{idx[t] for t in ts if all(p-1<=d<=p for p,d in zip(q,t))}
            for q in labels if eligible(q)}
    inst = {}
    for p in it.product(range(1,B+1),repeat=6):
        qs = tuple(tuple(p[j] for j in js) for js in fe)
        if all(q in good for q in qs):
            inst[p] = (qs,[])
    for q in quads:
        d0 = [None]*6
        for js,r in zip(fe,q):
            for j,d in zip(js,r):
                d0[j] = d
        ids = tuple(idx[r] for r in q)
        for p in it.product(*(range(max(1,d),d+2) for d in d0)):
            if p in inst:
                inst[p][1].append(ids)
    print("stack",k,"eligible triangle, K4 labels:",len(good),len(inst),
          "geometric triple types, quadruple face-type vectors:",len(ts),len(quads))
    for h in range(20):
        print("height",h,"number of permitted triple types per triangle labeling:",
              sorted(Counter(map(len,good.values())).items()))
        nxt = {q:s.copy() for q,s in good.items()}
        for qs,ext in inst.values():
            support = {a for a,b,c,d in ext if b in good[qs[1]]
                       and c in good[qs[2]] and d in good[qs[3]]}
            nxt[qs[0]].intersection_update(support)
        if nxt==good:
            print("fixed point; empty labelings:", [q for q,s in good.items() if not s][:16])
            break
        good = nxt

for k in (2,3):
    stack_test(k)

def add_face_vertex(G,tri):
    H=G.copy()
    H.add_edges_from((len(G),i) for i in tri)
    return H
def triangulations(n):
    seed=nx.complete_graph(4)
    while len(seed)<n:
        seed=add_face_vertex(seed,(0,1,len(seed)-1))
    seen=[seed]
    for G in seen:
        _,em=nx.check_planarity(G)
        for a,b in G.edges:
            c=em[a][b]["cw"]
            d=em[a][b]["ccw"]
            if G.has_edge(c,d):
                continue
            H=G.copy()
            H.remove_edge(a,b)
            H.add_edge(c,d)
            deg=sorted(dict(H.degree()).values())
            if not any(deg==sorted(dict(F.degree()).values()) and nx.is_isomorphic(H,F)
                       for F in seen):
                seen.append(H)
    return seen
for n in (7,8):
    for j,G in enumerate(triangulations(n)):
        H=G.copy()
        while len(H)>4 and min(dict(H.degree()).values())==3:
            H.remove_node(next(v for v,d in H.degree if d==3))
        print("triangulation",n,j,"degrees",tuple(sorted(dict(G.degree()).values())),
              "after degree-3 deletions",tuple(sorted(dict(H.degree()).values())),
              "graph6",nx.to_graph6_bytes(G,header=False).decode().strip())
print("native compilers available:",bool(shutil.which("g++") or shutil.which("clang++")))
```
