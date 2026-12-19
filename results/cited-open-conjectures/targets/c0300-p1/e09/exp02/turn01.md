```python
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from threading import Timer
import networkx as nx
from pysat.solvers import Solver

def graph(n, edges):
    G = nx.empty_graph(n)
    G.add_edges_from(edges)
    return G

def alpha_oracle(G):
    adj = [sum(1 << u for u in G[v]) for v in range(len(G))]
    @cache
    def a(S):
        if not S:
            return 0
        b = S & -S
        return max(a(S ^ b), 1 + a((S ^ b) & ~adj[b.bit_length()-1]))
    return a

def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()

bases = defaultdict(list)

def register(G):
    n = len(G)
    k = (3*n - 1)//8
    full = (1 << n)-1
    assert nx.is_connected(G) and max(dict(G.degree()).values()) <= 3
    assert not any(nx.triangles(G).values())
    if alpha_oracle(G)(full) != k:
        return False
    H = G.copy()
    for u,v in sorted(G.edges()):
        H.remove_edge(u,v)
        if alpha_oracle(H)(full) > k:
            H.add_edge(u,v)
    if not nx.is_connected(H):
        return False
    for m, old in bases.items():
        for F in old:
            if m == n and nx.is_isomorphic(H,F):
                return False
            if m < n and nx.algorithms.isomorphism.GraphMatcher(H,F).subgraph_is_monomorphic():
                return False
    assert not nx.check_planarity(H)[0]
    bases[n].append(H)
    print("BASE", n, repr(g6(H)), "alpha", k, "edges", H.number_of_edges(),
          "degree-two", [v for v in H if H.degree(v)==2], flush=True)
    return True

tile = graph(8, [(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
F11seed = graph(11, list(tile.edges())+[(4,8),(6,8),(5,9),(7,9),(8,10),(9,10)])
assert register(F11seed)
P = graph(14, [(u,v) for i in range(7) for u,v in
               [(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)]])
assert register(P)

# Recover missing drawings using the obstruction theorem: an edge-minimal
# violating base containing no smaller exception must itself be an exception.
# Hamiltonicity is only a way to find the bases, not a restriction on lifts.
def hamilton_seeds(n, target, seconds):
    k = (3*n-1)//8
    C = nx.cycle_graph(n)
    chords = [(i,j) for i,j in combinations(range(n),2) if 3 <= j-i <= n-3]
    ids = {e:i+1 for i,e in enumerate(chords)}
    inc = [[ids[e] for e in chords if v in e] for v in range(n)]
    cnf = []
    for v,row in enumerate(inc):
        cnf.extend([[-x,-y] for x,y in combinations(row,2)])
        if n%2 and v==0:
            cnf.extend([[-x] for x in row])
        else:
            cnf.append(row)
    for K in combinations(range(n), k+1):
        if K[-1]-K[0]==n-1 or any(b==a+1 for a,b in zip(K,K[1:])):
            continue
        cnf.append([ids[e] for e in combinations(K,2) if e in ids])
    # In even order rotate a shortest chord to (0,d).
    distances = [None] if n%2 else list(range(3,n//2+1))
    for d in distances:
        if len(bases[n]) >= target:
            return
        assumptions = [] if d is None else (
            [ids[0,d]] + [-i for (u,v),i in ids.items() if min(v-u,n-v+u)<d])
        with Solver(name='g4', bootstrap_with=cnf) as s:
            timer = Timer(seconds, s.interrupt)
            timer.start()
            try:
                while len(bases[n]) < target:
                    ok = s.solve_limited(assumptions=assumptions, expect_interrupt=True)
                    if ok is not True:
                        print("base search", n, "shortest", d,
                              "exhausted" if ok is False else "time slice ended", flush=True)
                        break
                    positive = set(l for l in s.get_model() if l>0)
                    M = [e for e in chords if ids[e] in positive]
                    G = graph(n, list(C.edges())+M)
                    register(G)
                    for shift in ([0] if n%2 else range(n)):
                        for sign in (-1,1):
                            s.add_clause([-ids[tuple(sorted(((shift+sign*u)%n,(shift+sign*v)%n)))]
                                          for u,v in M])
            finally:
                timer.cancel()
                timer.join()

hamilton_seeds(14,2,4)

# If v has degree two in F19, deleting N[v] leaves 16 vertices.
# Restore its neighbors x,z to a tight core. Both x,z can be taken
# precisely with a set avoiding all their attachment vertices.
def recover19():
    cores = [nx.from_graph6_bytes(s.encode()) for s in
             ["OUOh?cH@?C_D_?O?_A??H","OUOh?cH@?C_E_?O?_@??H","OcP`_oG@GC?H?H?ES???E"]]
    cores.append(nx.disjoint_union(tile,tile))
    def visit(H, ports, last):
        if len(bases[19]) == 2:
            return
        a = alpha_oracle(H)
        full = (1<<16)-1
        assert a(full) == 6
        groups = [(p,) for p in ports] + [(p,q) for p,q in combinations(ports,2)
                                         if not H.has_edge(p,q)]
        for X,Z in combinations(groups,2):
            if not set(X).isdisjoint(Z):
                continue
            banned = sum(1<<p for p in X+Z)
            if a(full ^ banned) <= 5:
                G = graph(19, list(H.edges()) + [(16,17),(17,18)] +
                          [(16,p) for p in X] + [(18,p) for p in Z])
                if nx.is_connected(G):
                    register(G)
                    if len(bases[19]) == 2:
                        return
        for p,q in combinations(ports,2):
            if (p,q)<=last or H.has_edge(p,q) or set(H[p]) & set(H[q]):
                continue
            J = H.copy()
            J.add_edge(p,q)
            visit(J,[r for r in ports if r not in (p,q)],(p,q))
    for H in cores:
        visit(H,sorted(v for v in H if H.degree(v)==2),(-1,-1))

recover19()
if len(bases[19])<2:
    hamilton_seeds(19,2,20)

# Try a three-edge cut for F22. The eight entries of a side signature
# are alpha(side minus a forbidden port mask). Complementary forbidden
# masks allocate every matching edge to its two sides without conflict.
def matchings(V):
    if not V:
        yield ()
        return
    u,*rest = V
    for j,v in enumerate(rest):
        if v-u >= 3:
            for tail in matchings(rest[:j]+rest[j+1:]):
                yield ((u,v),)+tail

def fragments(n):
    reps = {}
    path = [(i,i+1) for i in range(n-1)]
    for x in range(1,n-1):
        for M in matchings([v for v in range(n) if v!=x]):
            H = graph(n,path+list(M))
            a = alpha_oracle(H)
            p = (0,x,n-1)
            sig = tuple(a(((1<<n)-1) ^ sum(1<<p[j] for j in range(3) if b>>j&1))
                        for b in range(8))
            reps.setdefault(sig,(H,p))
    return reps

def try_cut(left,right):
    for L,(H,p) in left.items():
        for R,(J,q) in right.items():
            for perm in permutations(range(3)):
                def other_mask(b):
                    return sum(1<<perm[j] for j in range(3) if not (b>>j&1))
                if max(L[b]+R[other_mask(b)] for b in range(8)) != 8:
                    continue
                G = nx.disjoint_union(H,J)
                G.add_edges_from((p[j],len(H)+q[perm[j]]) for j in range(3))
                if register(G):
                    return True
    return False

sides = fragments(11)
if not try_cut(sides,sides):
    hamilton_seeds(22,1,7)

# Lexicographic Kruskal tree, lexicographic cotree bits, sheet vertex i+n*s.
# With the tree straight, precisely signing zero is disconnected.
for n in (14,19,22):
    for G in bases[n]:
        E = sorted(tuple(sorted(e)) for e in G.edges())
        uf = nx.utils.UnionFind(range(n))
        tree,chords = [],[]
        for u,v in E:
            if uf[u] != uf[v]:
                tree.append((u,v))
                uf.union(u,v)
            else:
                chords.append((u,v))
        survivors = []
        planar_bip = []
        for mask in range(1,1<<len(chords)):
            H = nx.empty_graph(2*n)
            for i,(u,v) in enumerate(tree+chords):
                cross = 0 if i<len(tree) else (mask>>(i-len(tree)))&1
                H.add_edge(u,v+n*cross)
                H.add_edge(u+n,v+n*(1-cross))
            if nx.check_planarity(H)[0]:
                (planar_bip if nx.is_bipartite(H) else survivors).append(mask)
        print("LIFTS", repr(g6(G)), "total", 1<<len(chords), "planar bipartite", planar_bip,
              "connected planar nonbipartite", survivors, flush=True)
print("BASE COUNTS", {n:len(bases[n]) for n in (14,19,22)}, flush=True)
```
