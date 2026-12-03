```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def symbolic_audit(a, b):
    cycles = [list(range(a)), list(range(a, a+b))]
    defects = (0, a)  # Independent rotations put both defects here.
    V = list(range(a+b))
    side = lambda u: int(u >= a)
    pair = lambda u,v: tuple(sorted((u,v)))
    E = [pair(u, c[(i+1) % len(c)]) for c in cycles for i,u in enumerate(c)]
    R = [u for c in cycles for i,u in enumerate(c) if i % 2 == 0]
    cycle_edges = set(E)
    P = IDPool()
    new = P.id
    F, M = [], {}
    for u,v in combinations(V, 2):
        if (u,v) in cycle_edges or (u,v) == defects:
            continue
        if side(u) == side(v) and (u in defects or v in defects):
            continue
        M[u,v] = new()
    for u in V:
        incident = [z for e,z in M.items() if u in e]
        F.extend([[-p,-q] for p,q in combinations(incident,2)])
        if u in defects:
            F.append(incident)
    def equiv_or(z, terms):
        F.append([-z] + terms)
        F.extend([[-t,z] for t in terms])
    X, H = {}, {}
    adj = {i: [] for i in R}
    base = Counter()
    for i in R:
        X[i] = new()
        opp = defects[1-side(i)]
        equiv_or(X[i], [M[pair(u,opp)] for u in E[i] if pair(u,opp) in M])
    for i,j in combinations(R,2):
        z = H[i,j] = new()
        adj[i].append(z)
        adj[j].append(z)
        bridges = {pair(u,v) for u in E[i] for v in E[j]}
        if set(E[i]) & set(E[j]) or bridges & cycle_edges:
            F.append([z])
            base[i] += 1
            base[j] += 1
        else:
            equiv_or(z, [M[e] for e in sorted(bridges) if e in M])
    def atleast(out, terms, k, guards=()):
        if len(terms) < k:
            out.append([-g for g in guards])
        elif k > 0:
            clauses = CardEnc.atleast(terms, bound=k, vpool=P).clauses
            out.extend([[-g for g in guards] + c for c in clauses])
    def solve(extra):
        with Solver(name='g4', bootstrap_with=F+extra) as s:
            if not s.solve():
                return None
            return {v for v in s.get_model() if v > 0}
    def inspect(model):
        matching = [e for e,z in M.items() if z in model]
        G = nx.Graph(E + matching)
        L = nx.line_graph(G)
        names = {pair(*e):e for e in L}
        D = dict(nx.all_pairs_shortest_path_length(L))
        K = nx.Graph()
        K.add_nodes_from(R)
        for (i,j),z in H.items():
            near = D[names[E[i]]][names[E[j]]] <= 2
            assert near == (z in model)
            if near:
                K.add_edge(i,j)
        assert all(sum(X[i] in model for i in R if side(i)==s)==1 for s in (0,1))
        with Solver(name='g4') as s:
            cv = lambda i,k: 1+4*i+k
            for i in R:
                s.add_clause([cv(i,k) for k in range(4)])
            for i,j in K.edges:
                for k in range(4):
                    s.add_clause([-cv(i,k),-cv(j,k)])
            sat = s.solve()
            word = None
            if sat:
                pos = set(s.get_model())
                word = [2+next(k for k in range(4) if cv(i,k) in pos)
                        if i in R else 1 for i in V]
                classes = word + [0]*len(matching)
                edges = E + matching
                for i,j in combinations(range(len(edges)),2):
                    if classes[i] == classes[j]:
                        assert D[names[edges[i]]][names[edges[j]]] >= 2+(classes[i]>=2)
        return matching, K, None if word is None else ''.join(map(str,word))

    # A local cap failure is necessary for an edge-count violation:
    # deg(i) <= base(i) + 2 + X(i), with just two true X indicators.
    over, which = [], []
    for i in R:
        z = new()
        which.append(z)
        atleast(over, adj[i], base[i]+3, [z])
        atleast(over, adj[i], base[i]+4, [z,X[i]])
    over.append(which)
    m = solve(over)
    cap = sum(base.values()) + 2*len(R) + 2
    print((a,b), "local cap violation:", m is not None, "sum of caps:", cap, flush=True)
    if m is not None:
        matching,K,word = inspect(m)
        print("WITNESS", matching, sorted(K.degree()), word, flush=True)

    # Fully independent query: no degree-cap or propagation lemmas supplied.
    live = {i:new() for i in R}
    core = [list(live.values()), [-z for z in live.values()]]
    for i in R:
        nbr = []
        for j in R:
            if i == j:
                continue
            h = H[pair(i,j)]
            z = new()
            core.extend([[-z,h],[-z,live[j]],[-h,-live[j],z]])
            nbr.append(z)
        atleast(core, nbr, 4, [live[i]])
    m = solve(core)
    print((a,b), "nonempty proper min-degree-four subset:", m is not None, flush=True)
    if m is not None:
        matching,K,word = inspect(m)
        U = [i for i in R if live[i] in m]
        assert min(dict(K.subgraph(U).degree()).values()) >= 4
        print("CORE WITNESS", matching, U, sorted(K.edges()), word, flush=True)

    # Is the local upper bound attainable? Test such an H for coloring
    # directly, without using the critical-graph density theorem.
    tight = []
    for i in R:
        atleast(tight, adj[i], base[i]+2)
        atleast(tight, adj[i], base[i]+3, [X[i]])
    m = solve(tight)
    print((a,b), "all local caps simultaneously attained:", m is not None, flush=True)
    if m is not None:
        matching,K,word = inspect(m)
        print("tight example M, 2m, cycle word:", matching, 2*K.number_of_edges(), word, flush=True)

for a,b in [(3,15),(5,13),(7,11),(9,9)]:
    symbolic_audit(a,b)
```
