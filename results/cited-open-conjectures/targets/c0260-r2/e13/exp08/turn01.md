```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import factorial, comb, prod
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Fixed structural edges are (0,1), (2,3), ..., (22,23). No fixed colors.
M = [(2*i, 2*i+1) for i in range(12)]
owner = [v for v in range(26) for _ in range(2 if v < 24 else 3)]
P = [(i,j) for i,j in combinations(range(54), 2)
     if owner[i] != owner[j] and (owner[i],owner[j]) not in M+[(24,25)]]
pv = {p:k for k,p in enumerate(P,1)}
pool = IDPool(start_from=len(P)+1)
outer = Solver(name='g4')
for i in range(54):
    xs = [pv[p] for p in P if i in p]
    outer.add_clause(xs)
    outer.append_formula(CardEnc.atmost(xs, 1, vpool=pool,
                                         encoding=EncType.seqcounter).clauses)
byedge = {}
for (i,j),k in pv.items():
    byedge.setdefault((owner[i],owner[j]), []).append(k)
for xs in byedge.values():
    for a,b in combinations(xs,2):
        outer.add_clause([-a,-b])

def unrestricted(E):
    I = [set(range(0)) for _ in range(26)]
    for k,(u,v) in enumerate(E):
        I[u].add(k); I[v].add(k)
    N = [(I[u] | I[v]) - {k} for k,(u,v) in enumerate(E)]
    def x(i,c): return 6*i+c+1
    with Solver(name='g4') as s:
        for i in range(len(E)):
            xs = [x(i,c) for c in range(6)]
            s.add_clause(xs)
            for a,b in combinations(xs,2): s.add_clause([-a,-b])
            near = N[i].union(*(N[j] for j in N[i]))
            for j in near:
                if j >= i: continue
                for c in range(0 if j in N[i] else 2, 6):
                    s.add_clause([-x(i,c),-x(j,c)])
        if not s.solve(): return None
        pos = set(s.get_model())
        return [next(c for c in range(6) if x(i,c) in pos) for i in range(len(E))]

def count_repairings(allowed, active):
    # Exact colored-stub perfect-matching count, before any unencoded
    # connectivity or cross-color parallel-edge restrictions.
    active = set(active)
    ans = 1
    for c in range(6):
        group = sorted(i for i in active if lab[i] == c)
        idx = {i:k for k,i in enumerate(group)}
        nb = [0]*len(group)
        for i,j in allowed:
            if i in idx and j in idx:
                a,b = idx[i],idx[j]
                nb[a] |= 1<<b; nb[b] |= 1<<a
        @lru_cache(None)
        def pm(mask):
            if not mask: return 1
            q = mask & -mask
            rest = mask ^ q
            cand = rest & nb[q.bit_length()-1]
            n = 0
            while cand:
                b = cand & -cand
                n += pm(rest ^ b)
                cand ^= b
            return n
        ans *= pm((1<<len(group))-1)
        pm.cache_clear()
    return ans

# An exact lower bound on the size of the unrestricted parameter family:
# the free edges alone form three 24-to-25 paths, each with 8 internal
# vertices. Inclusion-exclusion removes structural edges from those paths.
coef = [1]
for _ in range(3):
    new = [0]*(len(coef)+4)
    for i,a in enumerate(coef):
        for j in range(5): new[i+j] += a*comb(8-j,j)
    coef = new
seqs = sum((-1)**j * a * (factorial(12)//factorial(12-j))
           * 2**j * factorial(24-2*j) for j,a in enumerate(coef))
theta = (seqs//6) * 2**24 * 6**2
assert seqs % 6 == 0
# Any single witness splits 54 free labels among even groups of size <=26.
# Concentrating two entries into the larger group increases the product
# of pairing counts, so the unconstrained maximum is at (26,26,2).
cap = prod(range(1,26,2))**2
print("outer pair variables, initial clauses:",len(P),outer.nof_clauses())
print("labeled theta subfamily:",theta,"universal single-witness upper:",cap,
      "necessary witnesses even for theta:",(theta+cap-1)//cap)

cuts = 0
graphs = set()
bad_sizes = []
struct_ordinary = Counter()
for t in range(512):
    while True:
        if not outer.solve():
            print("OUTER UNSAT; needs proof check",t); break
        pos = {k for k in outer.get_model() if 0 < k <= len(P)}
        Q = [p for p in P if pv[p] in pos]
        assert len(Q)==27 and len({i for p in Q for i in p})==54
        E = M+[(owner[i],owner[j]) for i,j in Q]
        G = nx.Graph(E)
        assert G.number_of_edges()==39 and all(G.degree(v)==3 for v in range(26))
        cc = list(nx.connected_components(G))
        if len(cc)==1: break
        for A in cc:
            outer.add_clause([pv[i,j] for i,j in P if (owner[i] in A)!=(owner[j] in A)])
            cuts += 1
    else:
        raise AssertionError
    if len(pos)!=27 or len(cc)!=1: break
    col = unrestricted(E)
    if col is None:
        print("POTENTIAL UNSAT: matched edges as above; free stub pairs",Q,
              "free vertex pairs",E[12:],flush=True)
        break
    # Independent check using actual shortest paths in the original line graph.
    L = nx.line_graph(G)
    ec = {tuple(sorted(e)):c for e,c in zip(E,col)}
    mins = [99]*6
    for e,ds in nx.all_pairs_shortest_path_length(L):
        c = ec[tuple(sorted(e))]
        for f,d in ds.items():
            if d and ec[tuple(sorted(f))]==c: mins[c] = min(mins[c],d)
    assert all(d >= (2 if c<2 else 3) for c,d in enumerate(mins))
    graphs.add(tuple(sorted(E[12:])))
    struct_ordinary[sum(c<2 for c in col[:12])] += 1
    S = [set() for _ in G]
    for (u,v),c in zip(E,col):
        if c>=2: S[u].add(c); S[v].add(c)
    lab = [-1]*54
    for (i,j),c in zip(Q,col[12:]): lab[i]=lab[j]=c
    for v in range(26):
        local = [lab[i] for i in range(54) if owner[i]==v]
        if v<24: local.append(col[v//2])
        assert len(set(local))==3
    assert all((S[u]&S[v]) <= {c} for (u,v),c in zip(M,col))
    allowed = {(i,j) for i,j in P if lab[i]==lab[j]
               and (S[owner[i]]&S[owner[j]]) <= {lab[i]}}
    assert set(Q) <= allowed
    bad = [pv[p] for p in P if p not in allowed]
    assert not pos.intersection(bad)
    if t<4:
        upper = count_repairings(allowed, range(54))
        # Fix a spanning tree and every edge of ordinary color 1. Any
        # remaining parallel pair would have to be of colors 0 and 1.
        T = nx.Graph(); T.add_nodes_from(G); T.add_edges_from(M)
        fixed = {p for p in Q if lab[p[0]]==1}
        T.add_edges_from((owner[i],owner[j]) for i,j in fixed)
        for p in Q:
            i,j = p; u,v = owner[i],owner[j]
            if not nx.has_path(T,u,v):
                T.add_edge(u,v); fixed.add(p)
        active = set(range(54)) - {i for p in fixed for i in p}
        lower = count_repairings({(i,j) for i,j in allowed
                                  if not T.has_edge(owner[i],owner[j])},active)
        assert 1 <= lower <= upper
        print("witness",t,"genuine connected simple coverage >=",lower,
              "all compatible pairings <=",upper,"compatible literals",len(allowed))
    if t==0:
        print("first certificate: ordered free stub pairs",Q,
              "colors on M followed by these pairs",''.join(map(str,col)),
              "class minimum line distances",mins,flush=True)
    bad_sizes.append(len(bad))
    outer.add_clause(bad)
else:
    print("pilot limit reached, not exhaustion")
print("witness clauses",len(bad_sizes),"distinct vertex-labeled graphs",len(graphs),
      "connectivity cuts",cuts,"clause size min/max",
      (min(bad_sizes),max(bad_sizes)) if bad_sizes else None,
      "histogram of ordinary-colored structural edges",sorted(struct_ordinary.items()))
outer.delete()
```
