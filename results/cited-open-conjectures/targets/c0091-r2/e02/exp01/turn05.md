```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

seeds = [
    'OF???]_WG?G`_AAA`O?K@', 'OJ???[KOH?Q@_C_A`O?K@',
    'OB???[KOL?Q@_CW?`O?K@', 'OJ???[K?L?Q@_COC`O?K@',
    'OI???[KOL?Q@_CK?`O?K@', 'OJ???[KOK?Q@_CGA`O?K@',
    'OJ???[KOL?Q?_C?B`O?K@', 'OB???[KoH?Q@_AW?`O?K@',
    'OH???[KoH?Q@_AS?`O?K@', 'OJ???[KoC?Q@GA?K`O?K@',
    'OB???[KoL?G@c?G@`O?K@', 'OB???[KoD?K@c??K`O?K@',
    'OF???[K?L?K@_COC`O?K@', 'OF???[KoH?G@_AG@`O?K@',
    'OF??GS?oL?K@A_@O`C?H@', 'OF??W[?oL?K@?G?G`?OGB',
    'OF??W[?oD?K@?G@G`?O@`', 'OF??W[?oL?K@?G@?`?O@B',
    'O^???[KOK??A?B?B`O?K@', 'OF??W[Ko?@?A?B?Bs?B?@'
]

def colour(G,k):
    V = sorted(G)
    idx = {v:i for i,v in enumerate(V)}
    def x(v,h): return 1+k*idx[v]+h
    F = []
    top = k*len(V)
    for i,v in enumerate(V):
        row = [x(v,h) for h in range(k)]
        F.append(row)
        F.extend([-a,-b] for a,b in combinations(row,2))
        for h in range(1,k):
            F.append([-x(v,h)]+[x(u,h-1) for u in V[:i]])
    for a,b in G.edges:
        F.extend([-x(a,h),-x(b,h)] for h in range(k))
    for v in V:
        N = list(G[v])
        if len(N)!=3: continue
        F.extend([-x(u,h) for u in N] for h in range(k))
        eq = []
        for a,b in combinations(N,2):
            top += 1
            eq.append(top)
            F.extend([-top,-x(a,h),x(b,h)] for h in range(k))
        F.append(eq)
    with Solver(name='g3', bootstrap_with=F) as s:
        if not s.solve(): return None
        M = set(s.get_model())
    c = {v:next(h for h in range(k) if x(v,h) in M) for v in V}
    assert all(c[a]!=c[b] for a,b in G.edges)
    assert all(len({c[u] for u in G[v]})==2 for v in V if G.degree(v)==3)
    return c

class Gap(Exception): pass

def impossible(G):
    if colour(G,4) is not None: return False
    c = colour(G,len(G))
    if c is None: return True
    for S in nx.connected_components(G):
        H = G.subgraph(S)
        if colour(H,4) is None:
            raise Gap(sorted(H.edges), {v:c[v] for v in sorted(S)})
    raise AssertionError("four-colourable components combine")

def g6(G):
    return nx.to_graph6_bytes(G,header=False).strip().decode()

cores = [nx.from_graph6_bytes(b'FFqbG')]
assert impossible(cores[0])
assert nx.is_isomorphic(cores[0],nx.from_graph6_bytes(b'Fp]Ag'))
for a,b in list(cores[0].edges):
    J = cores[0].copy()
    J.remove_edge(a,b)
    assert not impossible(J)

def obstruction(G):
    for K in cores:
        if len(K)>len(G) or K.number_of_edges()>G.number_of_edges(): continue
        f = next(nx.isomorphism.GraphMatcher(G,K).subgraph_monomorphisms_iter(),None)
        if f is not None:
            inv = {b:a for a,b in f.items()}
            return g6(K), [(inv[a],inv[b]) for a,b in K.edges]
    # Minimize without assuming uniqueness. Subsequent branching separately
    # explores every way to destroy this particular obstruction.
    J = G.copy()
    for a,b in list(G.edges):
        J.remove_edge(a,b)
        if not impossible(J): J.add_edge(a,b)
    J.remove_nodes_from(list(nx.isolates(J)))
    assert nx.is_connected(J) and impossible(J)
    cores.append(J)
    print("new minimal obstruction",repr(g6(J)),len(J),J.number_of_edges(),flush=True)
    return g6(J), list(J.edges)

def explore(G):
    seen = defaultdict(list)
    uses = Counter()
    leaves = 0
    stack = [G]
    while stack:
        H = stack.pop()
        # The key is only a filter; every identification gets an exact VF2 check.
        key = (len(H),H.number_of_edges(),
               tuple(sorted((d,tuple(sorted(H.degree(u) for u in H[v]))) for v,d in H.degree)))
        bucket = seen[key]
        if any(nx.is_isomorphic(H,J) for J in bucket): continue
        bucket.append(H)
        if not impossible(H):
            leaves += 1
            continue
        name,cut = obstruction(H)
        uses[name] += 1
        # A gap subgraph cannot contain all these edges: its unrestricted
        # witness would restrict to a witness on the impossible obstruction.
        for a,b in cut:
            J = H.copy()
            J.remove_edge(a,b)
            stack.extend(J.subgraph(S).copy() for S in nx.connected_components(J))
    return leaves,uses

try:
    total = Counter()
    for seed in seeds:
        leaves,uses = explore(nx.from_graph6_bytes(seed.encode()))
        print("seed",repr(seed),"4-SAT leaves",leaves,"unrestricted-UNSAT by core",dict(uses),flush=True)
        total.update({'4-SAT':leaves,'unrestricted-UNSAT':sum(uses.values())})
    print("order 16 search totals, summed per seed",dict(total))
    print("all edge-minimal obstruction types encountered",
          [(repr(g6(K)),len(K),K.number_of_edges()) for K in cores])
except Gap as hit:
    print("GAP seed",repr(seed),"connected core edges and unrestricted colouring",hit.args,flush=True)
```
