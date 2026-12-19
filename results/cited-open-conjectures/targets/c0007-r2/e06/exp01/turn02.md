```python
from itertools import combinations as cb, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from hashlib import sha256

def floor_red(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def mask(G):
    return sum(1<<k for k,(i,j) in enumerate(cb(range(len(G)),2)) if G.has_edge(i,j))

def comps(t,n):
    if n==1:
        yield (t,)
    else:
        for i in range(t+1):
            for rest in comps(t-i,n-1):
                yield (i,)+rest

def shapes(m,d,caps):
    for H in nx.graph_atlas_g():
        if len(H)!=m: continue
        H=nx.convert_node_labels_to_integers(H)
        deg=tuple(H.degree(i) for i in range(m))
        subs=[]; req=[]
        for r in range(1,m+1):
            for U in cb(range(m),r):
                h=sum(H.has_edge(*p) for p in cb(U,2))
                if h<floor_red(r+1): break
                subs.append((U,h))
                if h==r*(r-1)//2:
                    if r not in caps: break
                    common=sum(all(H.has_edge(i,j) for i in U) for j in range(m))
                    req.append((U,max(sum(deg[i] for i in U),d+common-caps[r])))
            else: continue
            break
        else:
            autos=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            yield H,deg,subs,req,autos

def profiles(n,d,e,arange,caps,isolates=False):
    m=n-d-1
    for H,deg,subs,req,autos in shapes(m,d,caps):
        h=H.number_of_edges()
        for a in arange:
            extra=d*(m+1)+a-h-e
            if extra<0: continue
            for z in comps(extra,m):
                w=tuple(x+y for x,y in zip(deg,z))
                if max(w)>d or (isolates and any(w[i] and not deg[i] for i in range(m))): continue
                if any(tuple(w[p[i]] for i in range(m))<w for p in autos): continue
                if any(sum(w[i] for i in U)<b for U,b in req): continue
                if any(a+d*len(U)+hs-sum(w[i] for i in U) <
                       max(floor_red(d+len(U)),floor_red(d+1+len(U))-d) for U,hs in subs): continue
                yield H,a,w

# Improve the 11-side cap from 27 to 26. An 11-vertex triangle-free
# side has alpha<=5, so is nonbipartite, and its maximum degree is <=5.
# A shortest odd cycle of length g has total degree <=22: its outsiders
# have <=2 cycle neighbours. Thus 55-2e >= 5g-22 >= 3.
# At e=26 equality forces g=5; every outsider has two cycle neighbours
# and degree five. Group it with the cycle vertex having the same two
# cycle neighbours. Nonconsecutive types cannot be adjacent, and the two
# types neighbouring any type form an independent set of size <=5.
# Consequently all edges incident to outsiders between adjacent types
# must be present. The original C5 supplies all other required edges.
bases={11:[],12:[]}
for z in comps(6,5):
    m=tuple(x+1 for x in z)
    G=nx.Graph()
    types=[i for i in range(5) for j in range(m[i])]
    G.add_nodes_from(range(11))
    G.add_edges_from((i,j) for i,j in cb(range(11),2) if (types[i]-types[j])%5 in (1,4))
    if G.number_of_edges()==26 and max(dict(G.degree()).values())<=5:
        if not any(nx.is_isomorphic(G,F) for F in bases[11]): bases[11].append(G)
print("11-side e=26 base masks",list(map(mask,bases[11])),flush=True)

outer=list(profiles(25,18,213,range(91,96),{1:18,2:12,3:5,4:0},True))
print("213 after cap 95, red-maximal:",[(a,mask(H),w) for H,a,w in outer],flush=True)

side_profiles={}
for d,cap in [(11,26),(12,29)]:
    side_profiles[d]=list(profiles(18,d,95,range(floor_red(d),cap+1),{1:d,2:5,3:0}))
    print("18-side e=95, d=",d,"(base e,H mask,w):",
          [(a,mask(H),w) for H,a,w in side_profiles[d]],flush=True)
    assert all(a==cap for H,a,w in side_profiles[d])

def card(cnf,P,ls,k,kind):
    if kind=="equals" and not 0<=k<=len(ls):
        cnf.append([]); return
    if kind=="atmost" and k>=len(ls): return
    if k<0:
        cnf.append([]); return
    cnf.extend(getattr(CardEnc,kind)(lits=ls,bound=k,vpool=P,encoding=EncType.seqcounter).clauses)

# Recover the ordered 12-side bases at 29 edges without assuming any
# earlier 12-side attachment result. The degree deficits total two.
V=range(12); E=list(cb(V,2)); P=IDPool()
x={p:P.id(p) for p in E}
cnf=[[-x[p] for p in cb(t,2)] for t in cb(V,3)]
for a,b,c,d,e,f in cb(V,6):
    cnf.append([x[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])
# Enumerate with the degree cap and global edge lower bound; 30 edges
# is impossible by the same shortest-odd-cycle argument (25>24).
for i in V: card(cnf,P,[v for p,v in x.items() if i in p],5,"atmost")
card(cnf,P,list(x.values()),29,"equals")
ordered=[]
with Solver(name="g4",bootstrap_with=cnf) as s:
    while s.solve():
        model=set(s.get_model())
        G=nx.Graph(); G.add_nodes_from(V); G.add_edges_from(p for p in E if x[p] in model)
        ordered.append(mask(G))
        if not any(nx.is_isomorphic(G,F) for F in bases[12]): bases[12].append(G)
        s.add_clause([-x[p] if x[p] in model else x[p] for p in E])
print("12-side e=29 ordered count",len(ordered),"unordered representative masks",
      list(map(mask,bases[12])),"catalogue digest",
      sha256(str(sorted(ordered)).encode()).hexdigest(),flush=True)

# Exact cross-edge feasibility in the 18-side for each 95-edge profile.
# This stage relaxes the order only; require no red K4 and no blue K6.
# Within each of the two known parts enumerate only monochromatic cliques.
def inside_cliques(G,k,red):
    return [t for t in cb(range(len(G)),k)
            if all(G.has_edge(i,j)==red for i,j in cb(t,2))]

survivors=[]
for d in (11,12):
    m=17-d
    for H,a,w in side_profiles[d]:
        for gi,G in enumerate(bases[d]):
            P=IDPool(); c=[]
            x={(i,j):P.id((i,j)) for i in range(d) for j in range(m)}  # blue
            for j in range(m): card(c,P,[x[i,j] for i in range(d)],w[j],"equals")
            for i in range(d):
                card(c,P,[-x[i,j] for j in range(m)],d-1-G.degree(i),"atmost")
            for red,k in [(True,4),(False,6)]:
                for r in range(1,k):
                    for U in inside_cliques(G,r,red):
                        for T in inside_cliques(H,k-r,red):
                            c.append([(1 if red else -1)*x[i,j] for i in U for j in T])
            with Solver(name="g4",bootstrap_with=c) as s:
                if s.solve():
                    sol=set(s.get_model())
                    cross=sum(1<<(i*m+j) for (i,j),v in x.items() if v in sol)
                    survivors.append((d,mask(G),mask(H),w,cross))
print("unordered 95-edge cross-profile survivors",len(survivors),survivors,flush=True)
```
