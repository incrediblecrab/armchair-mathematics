```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
import re
import networkx as nx
from pysat.solvers import Solver

seeds = {
    584: 'kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W',
    560: 'kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U?????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W'.replace('U?????Ao','U????Ao').replace('O?????@??????AO?G','O?????@??????AO?G'),
    588: 'k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O?????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W'
}
colorings = {
    584:'423013110321002150413102101040310242131003150412103101002410321010',
    560:'012154232101300141540213031010024103210103150412103101002410321010',
    588:'451101520423100130432012102310031504121031010024103210105104321010'
}
def edges(G):
    return sorted((min(u,v),max(u,v)) for u,v in G.edges())

def validates(G,E,C):
    if len(E)!=len(C) or any(c not in range(6) for c in C):
        return False
    for c in range(6):
        M = {e for e,k in zip(E,C) if k==c}
        V = {v for e in M for v in e}
        if len(V)!=2*len(M) or (c>=2 and set(edges(G.subgraph(V)))!=M):
            return False
    return True

def read_seed(name,s):
    # A graph6 string for order 44 has 1 header and 158 payload bytes.
    # If a transcribed run of '?' is too long, accept a repair only when
    # cubicity and the published edge-ordered coloring pick a unique string.
    excess = len(s)-159
    runs = list(re.finditer(r'\?+',s))
    matches = set()
    if 0<=excess<=4:
        for idx in combinations_with_replacement(range(len(runs)),excess):
            count = Counter(idx)
            if any(k>len(runs[i][0]) for i,k in count.items()):
                continue
            t = s
            for i,k in sorted(count.items(),reverse=True):
                a = runs[i].start()
                t = t[:a]+t[a+k:]
            G = nx.from_graph6_bytes(t.encode())
            if (all(d==3 for _,d in G.degree())
                and validates(G,edges(G),tuple(map(int,colorings[name])))):
                matches.add(t)
    if len(matches)!=1:
        print('Seed not used:',name,'length',len(s),'certified parses',len(matches),flush=True)
        return None
    t, = matches
    print('Verified seed:',name,'graph6:',t,flush=True)
    return nx.from_graph6_bytes(t.encode())

def cyclic_cut_sides(G):
    E = edges(G)
    masks = dict.fromkeys(E,0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            masks[min(u,v),max(u,v)] |= 1<<k
    by = defaultdict(list)
    for e,f in combinations(E,2):
        by[masks[e]^masks[f]].append((e,f))
    for group in by.values():
        for (e,f),(g,h) in combinations(group,2):
            if f>=g:
                continue
            cut = e,f,g,h
            if len(set(e+f+g+h))!=8:
                continue
            H = G.copy()
            H.remove_edges_from(cut)
            sides = list(nx.connected_components(H))
            if len(sides)!=2 or not all(H.subgraph(S).number_of_edges()>=len(S) for S in sides):
                continue
            assert all((u in sides[0])!=(v in sides[0]) for u,v in cut)
            yield sides

def encode(G,E):
    clauses = []
    for i,e in enumerate(E):
        row = list(range(6*i+1,6*i+7))
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
        for j,f in enumerate(E[:i]):
            if set(e)&set(f):
                cs = range(6)
            elif any(G.has_edge(u,v) for u in e for v in f):
                cs = range(2,6)
            else:
                continue
            clauses.extend([-(6*i+c+1),-(6*j+c+1)] for c in cs)
    return clauses

frags = []
origins = []
for name,seed in seeds.items():
    G = read_seed(name,seed)
    if G is None:
        continue
    cuts = list(cyclic_cut_sides(G))
    for sides in cuts:
        for S in sides:
            H = G.subgraph(S).copy()
            if any(len(F)==len(H) and nx.is_isomorphic(F,H) for F in frags):
                continue
            F = nx.relabel_nodes(H,dict(zip(sorted(S),range(len(S)))))
            frags.append(F)
            origins.append((name,tuple(sorted(S))))
    print('Seed',name,'cyclic cuts',len(cuts),'cumulative distinct fragments',len(frags),flush=True)

hist = Counter()
for fid,F in enumerate(frags):
    n = len(F)
    P = sorted(v for v,d in F.degree() if d==2)
    assert len(P)==4 and all(d in (2,3) for _,d in F.degree())
    H = F.copy()
    H.add_edges_from((v,n+i) for i,v in enumerate(P))
    E = edges(H)
    cnf = encode(H,E)
    good = 0
    with Solver(name='g4',bootstrap_with=cnf) as s:
        for q in P[1:]:
            left = {P[0],q}
            units = []
            for i,(u,v) in enumerate(E):
                if v>=n:
                    units.append(6*i+1)
                else:
                    for w in set((u,v))&set(P):
                        units.extend(-(6*i+c+1) for c in ((2,3) if w in left else (4,5)))
            if not s.solve(assumptions=units):
                print('Restricted template unavailable:',fid,'origin:',origins[fid],
                      'left:',sorted(left),flush=True)
                continue
            pos = {k for k in s.get_model() if k>0}
            C = [next(c for c in range(6) if 6*i+c+1 in pos) for i in range(len(E))]
            assert validates(H,E,C)
            for (u,v),c in zip(E,C):
                if v>=n:
                    assert c==0
                elif c>=2:
                    assert all((w in left)==(c in (4,5)) for w in set((u,v))&set(P))
            good += 1
            if n<=10:
                print('Witness:',fid,'origin:',origins[fid],'ports:',P,'left:',sorted(left),
                      'internal lex-edge coloring:',''.join(str(c) for (_,v),c in zip(E,C) if v<n))
    hist[n,good] += 1
print('(order, successful unordered splits out of 3) -> number of fragments:',sorted(hist.items()))
print('Total successful split tests:',sum(g*k for (n,g),k in hist.items()),'of',3*len(frags))
```
