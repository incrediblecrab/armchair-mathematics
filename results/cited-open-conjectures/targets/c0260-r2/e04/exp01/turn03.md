```python
from itertools import combinations
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Solver

seeds = {
584:'kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W',
560:'kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W',
588:'k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O?????@?????O?????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W'.replace('O?????@?????O?????AOC','O?????@?????O?????AOC')
}
seeds[588] = 'k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O?????AOC???B?????UO???????????o?????GG???????O???????????AO?????Ao?????@W'

def edge(u,v):
    return min(u,v),max(u,v)

def edges(G):
    return sorted(edge(u,v) for u,v in G.edges())

def four_cuts(G):
    # A cut vector is orthogonal mod 2 to every vector in a cycle basis.
    E = edges(G)
    masks = dict.fromkeys(E,0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            masks[edge(u,v)] |= 1<<k
    pairs = defaultdict(list)
    for i,j in combinations(range(len(E)),2):
        pairs[masks[E[i]]^masks[E[j]]].append((i,j))
    for group in pairs.values():
        for (i,j),(k,l) in combinations(group,2):
            if j >= k:
                continue
            cut = [E[s] for s in (i,j,k,l)]
            if len(set(v for e in cut for v in e)) != 8:
                continue
            H = G.copy()
            H.remove_edges_from(cut)
            sides = list(nx.connected_components(H))
            if len(sides)!=2 or not all(H.subgraph(S).number_of_edges() >= len(S) for S in sides):
                continue
            assert all((u in sides[0]) != (v in sides[0]) for u,v in cut)
            yield sides

def sat_data(G):
    E = edges(G)
    def x(i,c):
        return 6*i+c+1
    cnf = []
    for i,e in enumerate(E):
        cnf.append([x(i,c) for c in range(6)])
        cnf.extend([-x(i,c),-x(i,d)] for c,d in combinations(range(6),2))
        for j,f in enumerate(E[:i]):
            if set(e)&set(f):
                colors = range(6)
            elif any(G.has_edge(u,v) for u in e for v in f):
                colors = range(2,6)
            else:
                continue
            cnf.extend([-x(i,c),-x(j,c)] for c in colors)
    return E,cnf,x

def verify(G,E,C):
    for c in range(6):
        M = {e for e,k in zip(E,C) if k==c}
        ends = {v for e in M for v in e}
        assert len(ends)==2*len(M)
        if c>=2:
            assert set(edges(G.subgraph(ends)))==M

frags = []
labels = []
for name,seed in seeds.items():
    G = nx.from_graph6_bytes(seed.encode())
    assert len(G)==44 and all(d==3 for _,d in G.degree())
    cuts = list(four_cuts(G))
    for sides in cuts:
        for S in sides:
            H = G.subgraph(S).copy()
            if any(len(F)==len(H) and nx.is_isomorphic(F,H) for F in frags):
                continue
            frags.append(nx.relabel_nodes(H,dict(zip(sorted(S),range(len(S))))))
            labels.append((name,tuple(sorted(S))))
    print('Seed',name,'cyclic four-cuts:',len(cuts),'cumulative distinct fragments:',len(frags),flush=True)

# Look for a single composable state template, rather than assuming opposite
# fragments must alternate between two monochromatic boundary palettes.
# Joins are all ordinary 0; all strong masks are within A on the left,
# within B on the right, where A={4,5}, B={2,3}. Then any ring closes.
hist = Counter()
cert = {}
miss = []
for fid,F in enumerate(frags):
    P = tuple(sorted(v for v,d in F.degree() if d==2))
    assert len(P)==4 and all(d in (2,3) for _,d in F.degree())
    H = F.copy()
    H.add_edges_from((v,len(F)+k) for k,v in enumerate(P))
    E,cnf,x = sat_data(H)
    pendant = [x(i,0) for i,(u,v) in enumerate(E) if v>=len(F)]
    assert len(pendant)==4
    passed = 0
    with Solver(name='g4',bootstrap_with=cnf) as s:
        for L in combinations(P,2):
            if P[0] not in L:
                continue  # Exchanging A and B proves the reverse direction.
            assumptions = pendant.copy()
            for i,(u,v) in enumerate(E):
                if v>=len(F):
                    continue
                for w in set((u,v))&set(P):
                    assumptions.extend(-x(i,c) for c in ((2,3) if w in L else (4,5)))
            if not s.solve(assumptions=assumptions):
                miss.append((fid,L))
                continue
            model = {v for v in s.get_model() if v>0}
            C = [next(c for c in range(6) if x(i,c) in model) for i in range(len(E))]
            verify(H,E,C)
            for i,(u,v) in enumerate(E):
                if v>=len(F):
                    assert C[i]==0
                elif C[i]>=2:
                    for w in set((u,v))&set(P):
                        assert (C[i] in (4,5)) == (w in L)
            cert[fid,L] = tuple(c for c,(_,v) in zip(C,E) if v<len(F))
            passed += 1
    hist[len(F),passed] += 1
print('(order, directional splits realized out of 3) -> fragment count:',sorted(hist.items()))
print('Total successful directional split tests:',len(cert),'of',3*len(frags))
for fid,L in miss:
    print('Directional test inconclusive:',fid,labels[fid],L)
for fid in range(len(frags)):
    if len(frags[fid]) not in (8,10):
        continue
    print('Small fragment',fid,edges(frags[fid]),'port set',sorted(v for v,d in frags[fid].degree() if d==2))
    for (j,L),cs in cert.items():
        if j==fid:
            print('  left',L,'internal lex-edge coloring',''.join(map(str,cs)))
```
