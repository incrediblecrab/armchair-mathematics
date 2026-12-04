```python
import os, pickle, tempfile
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path
from pysat.solvers import Solver

def alpha(G):
    vs = sorted(G)
    ix = {v:i for i,v in enumerate(vs)}
    adj = [sum(1 << ix[u] for u in G[v]) for v in vs]
    @lru_cache(None)
    def f(S):
        if not S:
            return 0
        T = S
        best = -1
        while T:
            b = T & -T
            T ^= b
            N = adj[b.bit_length()-1] & S
            d = N.bit_count()
            if d <= 1:
                return 1 + f(S & ~(b | N))
            if d > best:
                best, pivot, nbr = d, b, N
        C = front = S & -S
        while front:
            b = front & -front
            front ^= b
            add = adj[b.bit_length()-1] & S & ~C
            C |= add
            front |= add
        if C != S:
            return f(C) + f(S ^ C)
        return max(f(S ^ pivot), 1 + f(S & ~(pivot | nbr)))
    ans = f((1 << len(vs))-1)
    f.cache_clear()
    return ans

def odd_girth(G):
    vs = list(G)
    ix = {v:i for i,v in enumerate(vs)}
    n = len(vs)
    row, col = [], []
    for u,v in G.edges:
        i,j = ix[u],ix[v]
        row.extend((i,j,i+n,j+n))
        col.extend((j+n,i+n,j,i))
    A = csr_matrix((np.ones(len(row),dtype=np.int8),(row,col)),shape=(2*n,2*n))
    dist = shortest_path(A, directed=False, unweighted=True, indices=np.arange(n))
    return int(dist[np.arange(n),np.arange(n)+n].min())

H = nx.cycle_graph(4)
def path(G,u,v,L):
    inside = list(range(len(G),len(G)+L-1))
    nx.add_path(G,[u,*inside,v])
for i in range(2):
    w,x = i,i+2
    a,b,y,c,d,z = range(len(H),len(H)+6)
    H.add_nodes_from((a,b,y,c,d,z))
    for u,v,L in ((x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),
                  (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)):
        path(H,u,v,L)
assert (len(H),H.number_of_edges(),alpha(H),odd_girth(H)) == (68,78,31,13)
ok, emb = nx.check_planarity(H)
assert ok
seen = set()
def canon(c):
    return min(tuple(t[j:]+t[:j]) for t in (c,c[::-1]) for j in range(len(t)))
F = sorted(canon(emb.traverse_face(u,v,seen)) for u,v in emb.edges if (u,v) not in seen)
assert len(F)==12 and all(len(c)==13 for c in F)

def choose_base():
    for j in range(12):
        for sign in (-1,1):
            for rot in range(13):
                m = {F[j][h]:F[0][(rot+sign*h)%13] for h in range(13)}
                m.update(zip(sorted(set(H)-m.keys()),range(68,123)))
                G = nx.compose(H,nx.relabel_nodes(H,m))
                if alpha(G)==56:
                    faces = F[1:]+[tuple(m[v] for v in c) for h,c in enumerate(F) if h!=j]
                    return G,faces,(0,j,sign,rot)
G,faces,glue = choose_base()
assert (len(G),G.number_of_edges(),odd_girth(G))==(123,143,13)
assert nx.check_planarity(G)[0] and not nx.number_of_selfloops(G)

def edge(u,v):
    return (min(u,v),max(u,v))
side = {}
for h,c in enumerate(faces):
    for u,v in zip(c,c[1:]+c[:1]):
        side.setdefault(edge(u,v),[]).append(h)
assert len(side)==143 and all(len(z)==2 for z in side.values())
P, dual, used = [], [], set()
for u in sorted(v for v in G if G.degree(v)!=2):
    for v in sorted(G[u]):
        if edge(u,v) in used:
            continue
        p = [u,v]
        while G.degree(p[-1])==2:
            p.append(next(z for z in G[p[-1]] if z!=p[-2]))
        es = [edge(a,b) for a,b in zip(p,p[1:])]
        used.update(es)
        sides = {tuple(sorted(side[e])) for e in es}
        assert len(sides)==1
        P.append(p)
        dual.append(sides.pop())
assert len(used)==143
L = [len(p)-1 for p in P]
adj = {}
for i,p in enumerate(P):
    u,v = p[0],p[-1]
    adj.setdefault(u,[]).append((v,i))
    adj.setdefault(v,[]).append((u,i))
tight = set()
def cycles(s,u,V,E,cost):
    for v,e in adj[u]:
        d = cost+L[e]
        if e in E or d>13:
            continue
        if v==s and d==13:
            tight.add(tuple(sorted((*E,e))))
        elif v>s and v not in V and d<13:
            cycles(s,v,V|{v},(*E,e),d)
for s in adj:
    cycles(s,s,{s},(),0)
fac = [tuple(i for i,ends in enumerate(dual) if f in ends) for f in range(22)]
assert all(tuple(sorted(row)) in tight for row in fac)
print("base verified; branch vertices, chains, facial and total 13-cycles:",
      len(adj),len(P),len(fac),len(tight),flush=True)

# x_i is the number of selected edges on a maximal degree-two chain.
# Its thresholds are Boolean. All placements with the same x give isomorphic lifts.
n = len(P)
bits = [[i+1]+([n+i+1] if L[i]>=2 else []) for i in range(n)]
cnf = [[-b,a] for a,b in (z for z in bits if len(z)==2)]
for row in fac:
    V = [v for i in row for v in bits[i]]
    cnf.extend([[-a,-b,-c] for a,b,c in combinations(V,3)])
    cnf.extend(V[:h]+V[h+1:] for h in range(len(V)))
face_cnf = list(cnf)
cnf.extend([bits[i][0] for i in c] for c in sorted(tight))
D = nx.Graph()
D.add_edges_from(dual)
triangles = sorted((u,v,w) for u in D for v in D[u] if v>u
                   for w in set(D[u]) & set(D[v]) if w>v)
tri_assumptions = []
for u,v,w in triangles:
    from itertools import product
    rows = [[bits[i][0] for i,d in enumerate(dual) if d==edge(a,b)]
            for a,b in ((u,v),(v,w),(w,u))]
    tri_assumptions.extend(list(t) for t in product(*rows))

def density_excess(x):
    # Max of 13|E|-15|V|, including the empty graph. A positive maximizer
    # can be pruned to minimum degree two, hence uses only entire chains.
    N = nx.DiGraph()
    N.add_nodes_from(("s","t"))
    for v in adj:
        N.add_edge(v,"t",capacity=15)
    total = 0
    for i,p in enumerate(P):
        c = 15-2*(L[i]+x[i])
        if c<=0:
            continue
        total += c
        N.add_edge("s",("e",i),capacity=c)
        for v in (p[0],p[-1]):
            N.add_edge(("e",i),v,capacity=10000)
    return total-nx.minimum_cut_value(N,"s","t")

sample = []
hist = Counter()
with Solver(name="g4",bootstrap_with=cnf) as sat:
    for assumption in tri_assumptions+[[]]:
        for _ in range(3 if assumption else 32):
            if len(sample)>=48 or not sat.solve(assumptions=assumption):
                break
            M = set(sat.get_model())
            x = tuple(sum(v in M for v in z) for z in bits)
            sat.add_clause([-v if v in M else v for z in bits for v in z])
            assert sum(x)==22 and all(sum(x[i] for i in r)==2 for r in fac)
            assert all(sum(x[i] for i in r)>=2 for r in tight)
            cut = {edge(p[h],p[h+1]) for i,p in enumerate(P) for h in range(x[i])}
            B = nx.Graph()
            B.add_nodes_from(G)
            # Verify cut-space membership independently by integrating edge labels.
            lab = {0:0}
            for a,b in nx.bfs_edges(G,0):
                lab[b] = lab[a] ^ (edge(a,b) in cut)
            assert all((lab[u]^lab[v])==(edge(u,v) in cut) for u,v in G.edges)
            B.add_edges_from((u,v) for u,v in G.edges if edge(u,v) not in cut)
            for h,(u,v) in enumerate(sorted(cut),123):
                nx.add_path(B,[u,h,v])
            assert (len(B),B.number_of_edges(),odd_girth(B))==(145,165,15)
            Q = nx.Graph()
            Q.add_edges_from(dual[i] for i in range(n) if x[i])
            odd = not nx.is_bipartite(Q)
            excess = density_excess(x)
            A = alpha(B)
            hist[odd,excess,A] += 1
            sample.append((x,odd,excess,A))
print("sample counts (odd dual component, max density excess, exact unit A):",
      sorted(hist.items()),flush=True)
directory = tempfile.mkdtemp(prefix="cutlift6-")
with open(os.path.join(directory,"data.pkl"),"wb") as f:
    pickle.dump(dict(P=P,dual=dual,L=L,fac=fac,tight=sorted(tight),bits=bits,
                     face_cnf=face_cnf,cnf=cnf,sample=sample,glue=glue),f)
print("continuation data:",os.path.join(directory,"data.pkl"))
```
