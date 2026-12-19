```python
from itertools import combinations
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

r = (1, 1, 2, 3)
C = nx.Graph()
for cycle in [(0,3,9,2,1,8), (4,7,12), (5,6,13)]:
    nx.add_cycle(C, cycle)
C.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
labels = ("13","14","15","23","24","25","35","45")
Q = nx.Graph()
Q.add_nodes_from(range(8))
Q.add_edges_from((i,j) for i,j in combinations(range(8),2)
                 if set(labels[i]).isdisjoint(labels[j]))
cp, qp = (1,3,9,8), (6,2,7,5)
D = nx.disjoint_union(nx.convert_node_labels_to_integers(C, ordering="sorted"), Q)
D.add_edges_from((a,14+b) for a,b in zip(cp,qp))
D.remove_edges_from([(0,10),(6,7)])
dp = (0,10,6,7)

def catalogue(g, ports, keep_all=False):
    n = len(g)
    dist = dict(nx.all_pairs_shortest_path_length(g))
    ball = [[sum(1 << w for w in range(n) if dist[v][w] <= h)
             for v in range(n)] for h in range(4)]
    @lru_cache(None)
    def one_profile(c, mask):
        return tuple(sum(not (mask & ball[h][v]) for h in range(r[c]))
                     for v in ports)
    reps, full, used = {}, [], [0]*4
    count = 0
    def visit(rem, avail):
        nonlocal count
        if not rem:
            count += 1
            prof = tuple(zip(*(one_profile(c,used[c]) for c in range(4))))
            if prof not in reps or keep_all:
                col = tuple(next(c for c in range(4) if used[c] >> v & 1)
                            for v in range(n))
                reps.setdefault(prof,col)
                if keep_all:
                    full.append((prof,col))
            return
        a,b,c,d = avail
        if rem & ~(a|b|c|d):
            return
        two = (a&b)|(c&d)|((a|b)&(c|d))
        three = (a&b&(c|d))|(c&d&(a|b))
        t = (rem & ~two) or (rem & ~three) or (rem & ~(a&b&c&d)) or rem
        bit = t & -t
        v = bit.bit_length()-1
        for col in range(4):
            if bit & avail[col]:
                new = list(avail)
                new[col] &= ~ball[r[col]][v]
                used[col] ^= bit
                visit(rem ^ bit, new)
                used[col] ^= bit
    mask = (1 << n)-1
    visit(mask, [mask]*4)
    one_profile.cache_clear()
    return count, reps, full

tables = {}
for name,g,ports in [("Q",Q,qp),("C",C,cp),("D",D,dp)]:
    assert nx.is_connected(g) and {v for v in g if g.degree(v)==2} == set(ports)
    assert all(g.degree(v)==3 for v in set(g)-set(ports))
    count,reps,full = catalogue(g,ports,name=="Q")
    tables[name] = full if name=="Q" else list(reps.items())
    print(name, "internal colourings, joint profiles:", count,len(reps),
          "adjacent port pairs:", list(g.subgraph(ports).edges()), flush=True)

q = np.array([p for p,_ in tables["Q"]], dtype=np.int8)
c = np.array([p for p,_ in tables["C"]], dtype=np.int8)
assert len(q)==108
rad = np.array(r, dtype=np.int8)
left = (q[:,None,:2,:] + c[None,:,:2,:] >= rad).all(axis=(2,3))
def extension(order):
    right = (c[:,None,2:,:] + q[:,order,:][None,:,:,:] >= rad).all(axis=(2,3))
    mat = left @ right
    for i in range(2):
        for j in range(2):
            if C.has_edge(cp[i],cp[j+2]):
                mat &= ~((q[:,i,3]==0)[:,None] & (q[:,order[j],3]==0)[None,:])
    return mat
M, N = extension([2,3]), extension([3,2])
print("M,N nonzero entries:",int(M.sum()),int(N.sum()))
X, square, e, seen = M.copy(), M@M, 1, {}
while X.tobytes() not in seen:
    seen[X.tobytes()] = e
    Y = X @ N
    print("odd exponent, |M^e|, |M^e N|, closing states:",
          e,int(X.sum()),int(Y.sum()),int(Y.diagonal().sum()), flush=True)
    X = X @ square
    e += 2
print("odd power repetition: exponent",e,"equals",seen[X.tobytes()])

G = nx.Graph()
for i in range(2):
    o = 22*i
    G.add_edges_from((o+a,o+b) for a,b in Q.edges())
    G.add_edges_from((o+8+a,o+8+b) for a,b in C.edges())
    G.add_edges_from((o+8+a,o+b) for a,b in zip(cp[:2],qp[:2]))
    targets = qp[2:] if i==0 else qp[2:][::-1]
    G.add_edges_from((o+8+a,22*(1-i)+b) for a,b in zip(cp[2:],targets))
assert nx.is_connected(G) and len(G)==44 and all(d==3 for _,d in G.degree())
dist = dict(nx.all_pairs_shortest_path_length(G))
def lit(v,c):
    return 4*v+c+1
cnf = []
for v in G:
    cnf.append([lit(v,c) for c in range(4)])
    cnf.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(4),2))
for v,w in combinations(G,2):
    cnf.extend([-lit(v,c),-lit(w,c)] for c in range(4) if dist[v][w]<=r[c])
diag = (M@N).diagonal()
witness = None
with Solver(name="g4", bootstrap_with=cnf) as s:
    for i,(_,col) in enumerate(tables["Q"]):
        sat = s.solve(assumptions=[lit(v,t) for v,t in enumerate(col)])
        assert sat == bool(diag[i]), (i,sat,diag[i])
        if sat and witness is None:
            model = set(s.get_model())
            witness = [next(t for t in range(4) if lit(v,t) in model) for v in range(44)]
print("44-vertex intact CNF: all 108 diagonal tests agree;", int(diag.sum()), "SAT")
if witness is not None:
    minima = [min((dist[v][w] for v,w in combinations(G,2)
                   if witness[v]==witness[w]==t), default=float("inf")) for t in range(4)]
    assert all(d>h for d,h in zip(minima,r))
    print("seed witness in Q0,C0,Q1,C1 vertex order:",
          "".join(map(str,witness)), "class minimum distances:",minima)
```
