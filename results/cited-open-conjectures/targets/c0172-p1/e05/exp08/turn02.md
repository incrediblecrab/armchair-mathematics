```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

C = range(4)
rim = (0,2,8,3)
orders = [rim[s:]+rim[:s] for s in range(4)]
orders += [tuple(reversed(o)) for o in orders]
holes = [(0,1,7,3),(1,4,8,7)]

# Local order P,Q,a,b,c,d, then unused F labels in ascending order,
# then path interiors from x to y, left hole first.
def build(order, axes, lengths):
    G = nx.Graph()
    G.add_nodes_from(range(6))
    G.add_edges_from(product((0,1),(2,3,4,5)))
    G.add_edges_from([(2,3),(4,5)])
    f = dict(zip(order,(0,3,1,4)))
    for j in sorted(set(range(9))-set(f)):
        f[j] = len(G)
        G.add_node(f[j])
    for tri in ("016","024","046","146","248","357","358","578"):
        nx.add_cycle(G,[f[int(j)] for j in tri])
    faces = []
    for hole,axis,n in zip(holes,axes,lengths):
        v = tuple(f[j] for j in hole)
        u,x,w,y = v[axis:]+v[:axis]
        z = list(range(len(G),len(G)+n-1))
        G.add_nodes_from(z)
        path = [x]+z+[y]
        for j,k in zip(path,path[1:]):
            for pole in (u,w):
                tri = (pole,j,k)
                nx.add_cycle(G,tri)
                faces.append(tri)
    return G,faces

def fit(G,faces,D,bare):
    # For bare=True require that *every* subset of path guards can be
    # installed later on this one coloring. Otherwise install them all.
    J=G.copy()
    if not bare:
        for tri in faces:
            t=len(J)
            J.add_edges_from((t,v) for v in tri)
    V=lambda v,k:4*v+k+1
    cnf=[[V(0,0)],[V(1,1)],[V(5,D)]]
    for v in J:
        cnf.append([V(v,k) for k in C])
        cnf.extend([-V(v,j),-V(v,k)] for j,k in combinations(C,2))
        if v not in (0,1):
            for bad in combinations(C,min(3,J.degree(v))-1):
                cnf.append([V(w,k) for w in J[v] for k in C if k not in bad])
    for tri in faces:
        for u,w in combinations(tri,2):
            cnf.extend([-V(u,k),-V(w,k)] for k in C)
    with Solver(name="g3",bootstrap_with=cnf) as s:
        if not s.solve(): return None
        m=set(s.get_model())
    col=[next(k for k in C if V(v,k) in m) for v in range(len(J))]
    for d in (C if D==0 else (2,3)):
        cc=col[:]
        cc[5]=d
        assert all(len({cc[w] for w in J[v]})>=min(3,J.degree(v)) for v in J if v not in (0,1))
        assert all(len({cc[w] for w in tri})==3 for tri in faces)
    return tuple(col)

# Strong: any d works, independently of the cap. Weak: either d outside
# {P,Q} works. Never require either pole to see any colors from F.
for bare,ns in [(False,(1,2)), (True,range(1,7))]:
    hist=Counter()
    firstmiss={}
    for oi,axes,lens in product(range(8),product(range(2),repeat=2),product(ns,repeat=2)):
        G,faces=build(orders[oi],axes,lens)
        k=next((D for D in (0,2) if fit(G,faces,D,bare) is not None),None)
        hist[k]+=1
        firstmiss.setdefault(k,(oi,axes,lens))
    print("path guards", "arbitrary" if bare else "all",
          "strong / only weak / neither", [hist[k] for k in (0,2,None)],
          "first of each", firstmiss,flush=True)

# Explicit independent check on the canonical attached graph. In each
# plain sector choose a=P, and b,c to be the two complementary colors.
# Thus that sector alone supplies three distinct neighbors to BOTH poles.
F,faces=build(rim,(0,0),(2,2))
w=fit(F,faces,0,False)
assert w is not None
for tri in faces:
    t=len(F)
    F.add_edges_from((t,v) for v in tri)

def canon(p):
    u=list(dict.fromkeys(p))
    return tuple(u.index(v) for v in p)
words=[p for p in product(C,repeat=5) if canon(p)==p and all(p[i]!=p[i-1] for i in range(5))]
caps=[(d,h) for d in product(C,repeat=5) for h in C if len(set(d))>=3
      and all(len({h,d[i-1],d[i]})==3 for i in range(5))]
digest=lambda w:"".join(map(str,w))

def assembly(p,d,h):
    G=nx.Graph()
    col={"h":h}
    locals_=[]
    for i in range(5):
        P,Q=p[i],p[(i+1)%5]
        x,y=sorted(set(C)-{P,Q})
        if i in (0,2):
            W=[(P,Q,x,y)[k] for k in w]
            W[5]=d[i]
            edges=F.edges
        else:
            W=[P,Q,P,x,y,d[i]]
            edges=list(product((0,1),(2,3,4,5)))+[(2,3),(3,4),(4,5)]
        def lab(v):
            return ("p",(i+v)%5) if v<2 else (i,v)
        for v,k in enumerate(W):
            assert col.setdefault(lab(v),k)==k
        G.add_edges_from((lab(v),lab(z)) for v,z in edges)
        G.add_edges_from([("h",(i,5)),((i,5),((i+1)%5,5))])
        locals_.append(digest(W))
    masks={v:sorted({col[z] for z in G[v]}) for v in G}
    assert all(len(masks[v])>=min(3,G.degree(v)) for v in G)
    return G,col,masks,locals_

for p in words:
    S=[(d,h) for d,h in caps if all(len({p[i],d[i-1],d[i]})==3 for i in range(5))]
    weak=sum(all(d[i] not in (p[i],p[i+1]) for i in (0,2)) for d,h in caps)
    for d,h in caps:
        assembly(p,d,h)
    d,h=S[0]
    G,col,seen,loc=assembly(p,d,h)
    repeat=[(i,digest(seen["p",i])) for i in range(5) if p[i-1]==p[(i+1)%5]]
    print(digest(p),"all / d0,d2 exterior / rainbow shoulders",len(caps),weak,len(S),
          "repeated centers and colors",repeat)
    if p==words[0]:
        print("explicit h,d",h,digest(d),"sectors",loc,"star counts",dict(Counter(map(len,seen.values()))))
        guardable=[("h",(i,5),((i+1)%5,5)) for i in range(5)]
        guardable += [(("p",i),((i-1)%5,5),(i,5)) for i in range(5)]
        for mask in range(1<<10):
            J=G.copy()
            cc=col.copy()
            for j,tri in enumerate(guardable):
                if mask>>j&1:
                    k,=set(C)-{cc[v] for v in tri}
                    cc["g",j]=k
                    J.add_edges_from((("g",j),v) for v in tri)
            assert all(len({cc[z] for z in J[v]})>=min(3,J.degree(v)) for v in J)
        print("verified independent cone/shoulder guard masks",1<<10,flush=True)
```
