```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)
V = ["".join(z) for z in combinations("12345",2)]
P = nx.Graph()
P.add_nodes_from(V)
P.add_edges_from((u,v) for u,v in combinations(V,2) if set(u).isdisjoint(v))
K = P.subgraph(set(V)-{"12","34"}).copy()
order = sorted(K)
ports = ["35","45","15","25"]
D = dict(nx.all_pairs_shortest_path_length(K))
xs = [x for x in product(range(4),repeat=8)
      if next((c for c in x if c<2),1)==0
      and all(x[i]!=x[j] or D[u][v]>R[x[i]]
              for (i,u),(j,v) in combinations(enumerate(order),2))]
print("Core diameter",nx.diameter(K),"port pair distances",
      [D[u][v] for u,v in combinations(ports,2)],"largest B class",max(x.count(3) for x in xs))

# An orbit-compressed residual-odd-cycle certificate for the restored Petersen.
pent = []
for S in combinations(V,5):
    H = P.subgraph(S)
    if all(d==2 for _,d in H.degree()) and nx.is_connected(H):
        start = min(S)
        cyc = [start,min(H[start])]
        while len(cyc)<5:
            cyc.append(next(v for v in H[cyc[-1]] if v!=cyc[-2]))
        assert cyc[0] in H[cyc[-1]] and len(set(cyc))==5
        pent.append(tuple(cyc))
pairs = [(a,b) for b in [None]+V for a in V if a!=b]
print("Petersen edges",sorted(P.edges()),"eligible(B,maxA) pairs",len(pairs),
      "residual pentagon count histogram",
      dict(sorted(Counter(sum(a not in z and b not in z for z in pent) for a,b in pairs).items())))
for b in (None,"34","13"):
    print("A=12 B=",b,"residual odd cycle",next(z for z in pent if "12" not in z and b not in z))

E = [(0,3),(0,8),(0,10),(1,2),(1,3),(1,8),(2,9),(2,10),(3,9),
     (4,7),(4,11),(4,12),(5,6),(5,11),(5,13),(6,7),(6,13),(7,12),
     (8,9),(10,11),(12,13)]
G = nx.Graph()
G.add_nodes_from(range(14))
G.add_edges_from(E)
print("Minimizing base graph6:",nx.to_graph6_bytes(G,header=False).decode().strip())

def solve(J):
    d = dict(nx.all_pairs_shortest_path_length(J))
    def vtx(v,c): return 1+4*v+c
    clauses = [[vtx(v,c) for c in range(4)] for v in J]
    clauses += [[-vtx(v,c),-vtx(v,e)] for v in J for c,e in combinations(range(4),2)]
    clauses += [[-vtx(v,c),-vtx(w,c)] for v,w in combinations(J,2)
                for c in range(4) if d[v][w]<=R[c]]
    survivors = []
    with Solver(name="g3",bootstrap_with=clauses) as s:
        for x in xs:
            if s.solve(assumptions=[vtx(14+i,c) for i,c in enumerate(x)]):
                survivors.append("".join(map(str,x)))
    return survivors

def join(cap,p,m):
    J = cap.copy()
    J.add_nodes_from(range(14,22))
    J.add_edges_from((14+order.index(u),14+order.index(v)) for u,v in K.edges())
    J.add_edges_from((14+order.index(u),p[j]) for u,j in zip(ports,m))
    nx.set_node_attributes(J,{i:int(i>=14) for i in J},"core")
    return J

reps = [(0,1,2,3),(0,2,1,3),(0,3,1,2)]
wins = []
for e,f in combinations(sorted(E),2):
    if len(set(e+f))!=4:
        continue
    cap = G.copy()
    cap.remove_edges_from([e,f])
    if not nx.is_connected(cap):
        continue
    for m in reps:
        J = join(cap,e+f,m)
        ss = solve(J)
        assert len(ss)>=10
        if (e,f)==((1,3),(8,9)):
            print("Selected cut: matching",m,"labelled survivors",2*len(ss))
        if len(ss)==10:
            wins.append((e,f,m,J))
            if len(wins)==1:
                print("Sharp graph6:",nx.to_graph6_bytes(J,header=False).decode().strip())
                print("Normalized surviving core strings:",*ss)
                print("Sharp joined upper-neighbour rows:",[sorted(w for w in J[v] if w>v) for v in range(22)])
                y = list(map(int,"2131213000101000011122"))
                assert len(y)==22
                d = dict(nx.all_pairs_shortest_path_length(J))
                md = [min((d[u][v] for u,v in combinations(J,2) if y[u]==y[v]==c),default=float("inf"))
                      for c in range(4)]
                print("Witness class sizes",[y.count(c) for c in range(4)],"minimum distances",md)
                assert all(a>b for a,b in zip(md,R))
print("Minimizing joins on this base",[(e,f,m) for e,f,m,J in wins])
print("All isomorphic preserving the distinguished core:",
      all(nx.is_isomorphic(J,wins[0][3],node_match=lambda a,b:a["core"]==b["core"]) for _,_,_,J in wins))
```
