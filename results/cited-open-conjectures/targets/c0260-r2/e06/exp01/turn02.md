```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

seed = b"kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W"
parents = {
    "K4": nx.complete_graph(4), "K33": nx.complete_bipartite_graph(3, 3),
    "P": nx.petersen_graph(), "584": nx.from_graph6_bytes(seed)
}
# Role order: outgoing cycle port A, incoming cycle port B, spoke port C.
# All pendants are 0. These are exact sets, not allowed supersets.
profiles = {"T": ((2,), (4,), (2,4)), "U": ((3,), (5,), (2,4))}

def check(G, edges, colors):
    assert len(edges) == len(colors) == G.number_of_edges()
    assert {frozenset(e) for e in edges} == {frozenset(e) for e in G.edges()}
    for c in range(6):
        cls = [e for e,h in zip(edges,colors) if h == c]
        ends = {v for e in cls for v in e}
        assert len(ends) == 2*len(cls)
        if c >= 2:
            assert G.subgraph(ends).number_of_edges() == len(cls)

def local(G, r):
    ports = sorted(G[r])
    H = G.copy()
    H.remove_node(r)
    E = sorted(tuple(sorted(e)) for e in H.edges())
    n = len(E)
    for i,p in enumerate(ports):
        E.append((p, len(G)+i))
        H.add_edge(*E[-1])
    def x(i,c): return 1+6*i+c
    def y(i,c): return 1+6*len(E)+4*i+(c-2)
    F = []
    for i in range(len(E)):
        F.append([x(i,c) for c in range(6)])
        F.extend([-x(i,a),-x(i,b)] for a,b in combinations(range(6),2))
    L = nx.line_graph(H)
    idx = {frozenset(e):i for i,e in enumerate(E)}
    for e in L:
        i = idx[frozenset(e)]
        for f,d in nx.single_source_shortest_path_length(L,e,cutoff=2).items():
            j = idx[frozenset(f)]
            if i < j:
                F.extend([-x(i,c),-x(j,c)] for c in range(0 if d == 1 else 2,6))
    inc = [[i for i,e in enumerate(E[:n]) if p in e] for p in ports]
    for i,js in enumerate(inc):
        assert len(js) == 2
        for c in range(2,6):
            F.append([-y(i,c)] + [x(j,c) for j in js])
            F.extend([-x(j,c),y(i,c)] for j in js)
    states = {}
    with Minisat22(bootstrap_with=F) as s:
        for order in permutations(range(3)):
            for tag,profile in profiles.items():
                a = [x(n+i,0) for i in range(3)]
                for i,mask in zip(order,profile):
                    a.extend(y(i,c) if c in mask else -y(i,c) for c in range(2,6))
                if not s.solve(assumptions=a):
                    continue
                pos = set(v for v in s.get_model() if v > 0)
                digits = tuple(next(c for c in range(6) if x(j,c) in pos)
                               for j in range(len(E)))
                check(H,E,digits)
                assert digits[-3:] == (0,0,0)
                assert tuple(tuple(sorted(digits[j] for j in inc[i] if digits[j]>=2))
                             for i in order) == profile
                states[order,tag] = digits
    return ports,E,states

support = {}
sample = {}
for name,G in parents.items():
    count = Counter()
    for r in G:
        ports,E,states = local(G,r)
        for o in permutations(range(3)):
            tags = "".join(t for t in profiles if (o,t) in states)
            support[name,r,o] = tags
            count[tags] += 1
        if r == 0:
            for tag in profiles:
                if ((0,1,2),tag) in states:
                    digits = states[(0,1,2),tag]
                    sample[name,tag] = ports,E[:-3],digits[:-3]
                    print("root 0, sorted ports ABC:",name,tag,"".join(map(str,digits)))
    print("ordered local choices by exact profiles supported:",name,dict(count),flush=True)

# Each labeled template vertex has 384 ordered choices. One exact template
# witness is a word in T,U; count the union of its assignment boxes exactly.
counts = Counter(support.values())
print("local support histogram",dict(counts))
supported = sum(v for k,v in counts.items() if k)
print("exact-state assignment coverage",supported**10,"/",384**10)

cycles = [(0,1,2,3,4),(5,7,9,6,8)]
T = nx.petersen_graph()
role_neighbors = {}
for cyc in cycles:
    for i,v in enumerate(cyc):
        role_neighbors[v] = (cyc[(i+1)%5],cyc[(i-1)%5],(v+5)%10)
        assert set(role_neighbors[v]) == set(T[v])
rename = (0,1,3,2,5,4)
sizes = Counter()
for word in range(1<<10):
    H = nx.Graph()
    colors = {}
    port = {}
    def add(a,b,c):
        assert a != b and not H.has_edge(a,b)
        H.add_edge(a,b)
        colors[frozenset((a,b))] = c
    for v in range(10):
        key = ("K33","U") if (word>>v)&1 else ("K4","T")
        P,E,D = sample[key]
        for (i,j),c in zip(E,D):
            add((v,i),(v,j),rename[c] if v>=5 else c)
        for w,p in zip(role_neighbors[v],P):
            port[v,w] = (v,p)
    for v,w in T.edges():
        add(port[v,w],port[w,v],0)
    assert nx.is_connected(H) and all(d==3 for _,d in H.degree())
    E = list(H.edges())
    check(H,E,[colors[frozenset(e)] for e in E])
    sizes[len(H)] += 1
print("independent whole-graph checks for the binary exact witnesses:",sum(sizes.values()),
      "by expanded order:",dict(sorted(sizes.items())))
```
