```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

r = (1, 1, 2, 3)
P = (16, 17, 18)
G = nx.cycle_graph(16)
G.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
for p,(u,v) in zip(P, [(0,2),(1,3),(7,15)]):
    G.remove_edge(u,v)
    G.add_edges_from([(u,p),(p,v)])
d = dict(nx.all_pairs_shortest_path_length(G))
def var(v,c):
    return 4*v+c+1
cnf = []
for v in G:
    cnf.append([var(v,c) for c in range(4)])
    cnf.extend([[-var(v,c),-var(v,e)] for c,e in combinations(range(4),2)])
for u,v in combinations(range(19),2):
    cnf.extend([[-var(u,c),-var(v,c)] for c in range(4) if d[u][v] <= r[c]])

def profile(w,p):
    return tuple(min([s]+[d[p][v] for v in G if w[v]==c]) for c,s in enumerate(r))
def compatible(w,p,z,q):
    return all(a+1+b>s for a,b,s in zip(profile(w,p),profile(z,q),r))

# Extract two reusable words if possible. With low colours on all ports
# and colour 3 at distance >=2, opposite low colours suffice at any seam.
safe = [[-var(v,3)] for v in G if min(d[p][v] for p in P)<2]
W = {}
with Solver(name="g3",bootstrap_with=cnf+safe) as solver:
    for b in (0,1):
        a = [var(16,0),var(17,1),var(18,b)]
        if solver.solve(assumptions=a):
            for v in range(16):
                a.append(next(var(v,c) for c in range(4)
                              if solver.solve(assumptions=a+[var(v,c)])))
            w = tuple(next(c for c in range(4) if var(v,c) in a) for v in range(19))
            W[b] = w
            print("word",b,''.join(map(str,w)),"profiles",[profile(w,p) for p in P])
        else:
            print("no distant-3 word for port pattern",0,1,b)

if len(W)==2:
    # Rows list backward, forward, rung; each entry selects a word.
    rows = ((0,1,1),(0,1,0))
    hub = W[0]
    connectors = tuple(1-hub[p] for p in P)
    print("upper, lower, connectors by arm, hub",*rows,connectors,0)
    for k in (3,4):
        H = nx.Graph()
        colour = {}
        def block(name,b):
            w = W[b]
            for v in G:
                colour[name,v] = w[v]
            H.add_edges_from(((name,u),(name,v)) for u,v in G.edges())
        def seam(name,p,other,q):
            H.add_edge((name,p),(other,q))
        block("hub",0)
        for a,b in enumerate(connectors):
            s = (a,"subdivider")
            block(s,b)
            seam(s,18,"hub",P[a])
            for i in range(k):
                for row,spec in enumerate(rows):
                    for j,t in enumerate(spec):
                        n = (a,i,row,j)
                        block(n,t)
                        seam(n,16,(a,i,row,(j+1)%3),17)
                    seam((a,i,row,1),18,(a,(i+1)%k,row,0),18)
                if i==0:
                    for row in (0,1):
                        seam((a,i,row,2),18,s,P[row])
                else:
                    seam((a,i,0,2),18,(a,i,1,2),18)
        assert len(H)==19*(18*k+4) and nx.is_connected(H)
        assert set(dict(H.degree()).values())=={3}
        conflicts = sum(u!=v and colour[u]==colour[v] and h<=r[colour[u]]
                        for u,ds in nx.all_pairs_shortest_path_length(H,cutoff=3)
                        for v,h in ds.items())//2
        print("k, vertices, edges, intact-distance conflicts",k,len(H),H.number_of_edges(),conflicts)
        assert not conflicts
else:
    # Unrestricted fallback: SAT on repeated column templates. A role is
    # a whole 19-vertex word, and each seam type gets its exact clauses.
    for separate in (False,True):
        types = range(1+int(separate))
        roles = [(t,row,j) for t in types for row in range(2) for j in range(3)]+["s","h"]
        offset = {name:76*i for i,name in enumerate(roles)}
        def shift(l,n):
            return l+offset[n] if l>0 else l-offset[n]
        clauses = [[shift(l,n) for l in cl] for n in roles for cl in cnf]
        seams = []
        for t in types:
            for row in range(2):
                for j in range(3):
                    seams.append(((t,row,j),16,(t,row,(j+1)%3),17))
                for tt in types:
                    seams.append(((t,row,1),18,(tt,row,0),18))
        seams.append(((0,0,2),18,(0,1,2),18))
        t = int(separate)
        seams.extend([((t,row,2),18,"s",P[row]) for row in range(2)])
        seams.extend([("s",18,"h",p) for p in P])
        for n,p,m,q in seams:
            for u in G:
                for v in G:
                    h = d[p][u]+1+d[q][v]
                    clauses.extend([[-shift(var(u,c),n),-shift(var(v,c),m)]
                                    for c in range(4) if h<=r[c]])
        with Solver(name="g3",bootstrap_with=clauses) as solver:
            if not solver.solve():
                print("no shared-arm template with separate =",separate)
                continue
            model = set(solver.get_model())
        words = {n:tuple(next(c for c in range(4) if shift(var(v,c),n) in model)
                         for v in range(19)) for n in roles}
        assert all(w[u]!=w[v] or d[u][v]>r[w[u]]
                   for w in words.values() for u,v in combinations(range(19),2))
        assert all(compatible(words[n],p,words[m],q) for n,p,m,q in seams)
        print("verified universal template; separate =",separate,"seam types",len(seams))
        for n,w in words.items():
            print(n,''.join(map(str,w)))
        break
```
