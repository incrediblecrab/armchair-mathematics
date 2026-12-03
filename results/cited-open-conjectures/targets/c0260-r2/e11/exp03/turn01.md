```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

def edges(G):
    return [tuple(sorted(e)) for e in G.edges()]

def normalized(G):
    return nx.convert_node_labels_to_integers(G, ordering="sorted")

def three_colorable(E, pins=()):
    def var(i, c):
        return 3*i+c+1
    clauses = []
    inc = defaultdict(list)
    for i, (u,v) in enumerate(E):
        inc[u].append(i)
        inc[v].append(i)
        clauses.append([var(i,c) for c in range(3)])
        for c,d in combinations(range(3),2):
            clauses.append([-var(i,c),-var(i,d)])
    for I in inc.values():
        for i,j in combinations(I,2):
            for c in range(3):
                clauses.append([-var(i,c),-var(j,c)])
    if not pins:
        pins = list(zip(next(I for I in inc.values() if len(I)==3),range(3)))
    with Minisat22(bootstrap_with=clauses) as s:
        return s.solve(assumptions=[var(i,c) for i,c in pins])

class IsoDB:
    def __init__(self):
        self.buckets = defaultdict(list)
        self.items = []
    def add(self,G):
        G = normalized(G)
        A = nx.to_numpy_array(G,nodelist=range(len(G)),dtype=np.int64)
        T = A.copy()
        labs = [[] for _ in G]
        for k in range(2,11):
            T = T @ A
            for row,x in zip(labs,T.diagonal()):
                row.append(int(x))
        labels = list(map(tuple,labs))
        nx.set_node_attributes(G,dict(enumerate(labels)),"walks")
        bucket = self.buckets[tuple(sorted(labels))]
        if any(nx.is_isomorphic(G,H,node_match=lambda a,b:a["walks"]==b["walks"]) for H in bucket):
            return False
        bucket.append(G)
        self.items.append(G)
        return True

def insertions(G):
    E = edges(G)
    n = len(G)
    for i,(a,b) in enumerate(E):
        for j in range(i,len(E)):
            H = G.copy()
            H.remove_edge(a,b)
            if j == i:
                H.add_edges_from([(a,n),(n,n+1),(n,n+1),(n+1,b)])
            else:
                c,d = E[j]
                H.remove_edge(c,d)
                H.add_edges_from([(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)])
            yield H

def girth_ok(G):
    if nx.number_of_selfloops(G) or len(set(edges(G))) != G.number_of_edges():
        return False
    for v in G:
        seen = set(G[v]) | {v}
        for u in G[v]:
            add = set(G[u]) - {v}
            if not seen.isdisjoint(add):
                return False
            seen.update(add)
    return True

def cyc4(G):
    # A set of edges is a cut iff its incidence vector annihilates the cycle space.
    E = sorted(edges(G))
    col = dict.fromkeys(E,0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            col[tuple(sorted((u,v)))] |= 1<<k
    I = {x:e for e,x in col.items()}
    if 0 in I or len(I)!=len(E):
        return False
    for e,f in combinations(E,2):
        g = I.get(col[e]^col[f])
        if g is not None and not (set(e)&set(f)&set(g)):
            return False
    return True

P = nx.petersen_graph()
levels = {10:IsoDB(),12:IsoDB(),14:IsoDB()}
levels[10].add(nx.MultiGraph(P))
for n in [12,14]:
    for G in levels[n-2].items:
        for H in insertions(G):
            levels[n].add(H)
cores = [G for D in levels.values() for G in D.items if not three_colorable(edges(G))]
print("Petersen expansions, all / non-3-colorable:",
      [(n,len(D.items),sum(len(G)==n for G in cores)) for n,D in levels.items()],flush=True)

patches = IsoDB()
def patch(H):
    if (len(H) in (8,10,12,14) and sorted(dict(H.degree()).values())==[2]*4+[3]*(len(H)-4)
        and girth_ok(H) and nx.is_connected(H)):
        patches.add(nx.Graph(H))
for G in cores:
    E = edges(G)
    for u,v in set(E):
        H = G.copy()
        H.remove_nodes_from([u,v])
        patch(H)
    for e,f in combinations(E,2):
        if set(e).isdisjoint(f):
            H = G.copy()
            H.remove_edge(*e)
            H.remove_edge(*f)
            patch(H)

# Four dangling edges in any proper 3-edge-coloring have even color multiplicities.
patterns = [(0,0,0,0),(0,0,1,1),(0,1,0,1),(0,1,1,0)]
pieces = []
for H in patches.items:
    T = [v for v in H if H.degree(v)==2]
    E = edges(H)
    F = E+[(v,len(H)+j) for j,v in enumerate(T)]
    sig = {p for p in patterns if three_colorable(F,list(zip(range(len(E),len(F)),p)))}
    if len(sig)<4:
        pieces.append((H,T,sig))
print("Usable four-poles by order:",sorted(Counter(len(H) for H,T,s in pieces).items()),flush=True)

bases = IsoDB()
def accept(G):
    if (nx.is_connected(G) and all(d==3 for _,d in G.degree()) and girth_ok(G)
        and cyc4(G) and not three_colorable(edges(G))):
        bases.add(G)

for i,(H,T,s) in enumerate(pieces):
    for K,U,t in pieces[i:]:
        if len(H)+len(K) not in (18,20,22):
            continue
        for perm in permutations(range(4)):
            def compatible(p):
                q = tuple(p[perm.index(j)] for j in range(4))
                return tuple(int(c!=q[0]) for c in q) in t
            if any(compatible(p) for p in s):
                continue
            G = nx.disjoint_union(H,K)
            G.add_edges_from((T[j],len(H)+U[perm[j]]) for j in range(4))
            accept(G)

# Flower J5.
G = nx.Graph()
for i in range(5):
    G.add_edges_from((4*i,4*i+j) for j in (1,2,3))
    G.add_edge(4*i+1,4*((i+1)%5)+1)
    for j in (2,3):
        G.add_edge(4*i+j,4*((i+1)%5)+(j if i<4 else 5-j))
accept(G)

# Loupekine construction: Petersen minus a three-vertex path, three times.
H = P.copy()
H.remove_nodes_from([0,1,2])
idx = {v:i for i,v in enumerate(sorted(H))}
H = nx.relabel_nodes(H,idx)
L,R = ([idx[v] for v in sorted(set(P[x])-{1})] for x in (0,2))
z = idx[(set(P[1])-{0,2}).pop()]
for flips in product(range(2),repeat=3):
    G = nx.disjoint_union_all([H,H,H])
    # disjoint_union relabels by iteration order; normalize that order explicitly.
    G = nx.Graph()
    for i in range(3):
        G.add_edges_from((7*i+a,7*i+b) for a,b in H.edges())
        G.add_edge(21,7*i+z)
        for j in range(2):
            G.add_edge(7*i+R[j],7*((i+1)%3)+L[j^flips[i]])
    accept(G)

print("Distinct verified bases:",sorted(Counter(map(len,bases.items)).items()))
for G in sorted(bases.items,key=len):
    print(repr(nx.to_graph6_bytes(G,nodes=range(len(G)),header=False).strip().decode()))
```
