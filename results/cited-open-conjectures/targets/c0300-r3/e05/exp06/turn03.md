```python
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

eight = nx.from_graph6_bytes(b"GPq?jG")
codes = ["OqMB?KO?G@?A?B?@?AO?B", "OhcGGc@GG?_@?@O?_@K@@",
         "OhcGIC@?GC_@?@?C__K@@", "OhdGGC@?G?_@?H?C_GKC@",
         "OlCHGD@?G?_H@@?A`?K?`"]

def extensions(h, k, degree, low, high):
    n = len(h)
    available = [v for v in h if h.degree(v) < 3]
    adj = {v:set(h[v]) for v in h}
    choices = [(s,sum(1<<v for v in s)) for j in (0,1,2)
               for s in combinations(available,j)
               if len(s)<2 or s[1] not in adj[s[0]]]
    maxsets = [sum(1<<v for v in s) for s in nx.find_cliques(nx.complement(h)) if len(s)==k-1]
    for i,(a,ma) in enumerate(choices):
        for b,mb in (choices[i:] if degree==2 else [((),0)]):
            m = h.number_of_edges() + degree + len(a) + len(b)
            if not low <= m <= high:
                continue
            if any(h.degree(v) == 2 for v in set(a)&set(b)):
                continue
            if degree==2 and any(not s & (ma|mb) for s in maxsets):
                continue
            g=h.copy()
            g.add_edge(n,n+1)
            g.add_edges_from((n+1,v) for v in a)
            if degree==2:
                g.add_edge(n,n+2)
                g.add_edges_from((n+2,v) for v in b)
            if nx.check_planarity(g)[0]:
                yield g

def unique(gs):
    out = defaultdict(list)
    for g in gs:
        key = nx.weisfeiler_lehman_graph_hash(g)
        if not any(nx.is_isomorphic(g,h) for h in out[key]):
            out[key].append(g)
            yield g

seven = [g for g in nx.graph_atlas_g() if len(g)==7 and
         max(dict(g.degree()).values())<=3 and not any(nx.triangles(g).values()) and
         max(map(len,nx.find_cliques(nx.complement(g))))<=3 and nx.check_planarity(g)[0]]
ten = list(unique(g for h,d in [(h,2) for h in seven]+[(eight,1)]
                  for g in extensions(h,4,d,11,15)))
thirteen = list(unique(g for h in ten for g in extensions(h,5,2,17,19)))
missing = next((g for h in thirteen for g in extensions(h,6,2,23,23)
                if nx.is_connected(g)),None)
print("intermediate (7,10,13) counts:",len(seven),len(ten),len(thirteen),flush=True)
if missing is not None:
    assert max(map(len,nx.find_cliques(nx.complement(missing))))==6
    codes.append(g6(missing))
print("23-edge core:", None if missing is None else g6(missing),flush=True)

D=8
color = [sum(1<<j for j in x) for x in combinations(range(D),3)]
def signature(t):
    c=Counter(sum(((m>>j)&1)<<i for i,m in enumerate(t)) for j in range(D))
    return tuple(c[s] for s in range(8))
profiles={}
for y,z in product(color,repeat=2):
    t=(7,y,z)
    profiles.setdefault(signature(t),t)

def realizable(g,ports):
    idx={v:i for i,v in enumerate(g)}
    var=lambda v,c:1+D*idx[v]+c
    with Solver(name='g4') as sl:
        for v in g:
            for z in combinations(range(D),6):
                sl.add_clause([var(v,c) for c in z])
        for u,v in g.edges:
            for c in range(D):
                sl.add_clause([-var(u,c),-var(v,c)])
        ans=set()
        for sig,ms in profiles.items():
            if any(ports[i]==ports[j] and ms[i]!=ms[j] for i,j in combinations(range(3),2)):
                continue
            assumptions=[var(v,c)*(1 if m>>c&1 else -1)
                         for v,m in zip(ports,ms) for c in range(D)]
            if sl.solve(assumptions=assumptions):
                model={x for x in sl.get_model() if x>0}
                sets={v:sum(1<<c for c in range(D) if var(v,c) in model) for v in g}
                assert all(m.bit_count()>=3 for m in sets.values())
                assert all(not(sets[u]&sets[v]) for u,v in g.edges)
                assert tuple(sets[v] for v in ports)==ms
                ans.add(sig)
        return ans

types={}
for code in ["GPq?jG"]+codes:
    g=nx.from_graph6_bytes(code.encode())
    assert nx.check_planarity(g)[0] and max(dict(g.degree()).values())<=3
    assert not any(nx.triangles(g).values())
    assert 8*max(map(len,nx.find_cliques(nx.complement(g))))==3*len(g)
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    for r in sorted(g):
        if g.degree(r)!=3 or r!=min(f[r] for f in aut):
            continue
        ports=tuple(sorted(g[r]))
        h=g.copy()
        h.remove_node(r)
        types[(code,r)]=realizable(h,ports)
print("rooted punctures:", len(types),"ordered 8:3 profile counts:",
      [(k,len(v)) for k,v in types.items()],flush=True)

sharp=nx.Graph([(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1),(5,6)])
q=nx.Graph()
for i in range(7):
    q.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
q.remove_node(9)
q.remove_edge(0,1)
types["sharp"]=realizable(sharp,(4,6,6))
types["Q"]=realizable(q,(1,2,11))
print("sharp 8:3 profiles:",sorted(types["sharp"]),"Q profile count:",len(types["Q"]))

def permute(sig,p):
    return signature(tuple(profiles[sig][j] for j in p))
P=list(permutations(range(3)))
ordered={frozenset(permute(s,p) for s in vals)
         for vals in types.values() for p in P}
minimal=sorted([f for f in ordered if not any(g<f for g in ordered)],key=lambda f:(len(f),sorted(f)))
print("distinct ordered families:",len(ordered),"inclusion-minimal:",len(minimal))
for i,f in enumerate(minimal):
    owners=[(k,p) for k,v in types.items() for p in P if {permute(s,p) for s in v}==f]
    print("minimal",i,"size",len(f),"owner",owners[0],"profiles as port mask triples",
          [profiles[s] for s in sorted(f)] if len(f)<=8 else "omitted",flush=True)
```
