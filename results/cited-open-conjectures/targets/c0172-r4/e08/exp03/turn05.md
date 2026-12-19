```python
from collections import Counter
from itertools import product
from math import prod
import networkx as nx

parents = {
    "proper-only": b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",
    "Walsh": b"QhfBKWFAWD`B?bA@b?GCFK_Nw??",
    "G14": b"M|eKMD_OXDF@Bb?}?",
}
def sphere(code):
    g = nx.from_graph6_bytes(code)
    planar, emb = nx.check_planarity(g)
    assert planar
    seen = set()
    faces = sorted(tuple(sorted(emb.traverse_face(u,v,seen)))
                   for u in g for v in emb[u] if (u,v) not in seen)
    assert len(faces) == 2*len(g)-4 and all(len(f)==3 for f in faces)
    return g, emb, faces

for name, code in parents.items():
    g, emb, faces = sphere(code)
    paths = arbitrary = protected = 0
    for h in g:
        rim = list(emb.neighbors_cw_order(h))
        if len(rim) < 6: continue
        num = sum(not g.has_edge(rim[i], rim[(i+3)%len(rim)]) for i in range(len(rim)))
        paths += num
        arbitrary += num * 2**(len(faces)-len(rim))
        protected += num * 2**(len(g)-1)
    print(name, "paths", paths, "path/protected-subset pairs", protected,
          "path/arbitrary-old-face-marking pairs covered by maximality", arbitrary)

# Independently count colorings on the WHOLE graph in the tight G14 case.
# All old faces are marked here; properness of the OLD core follows from
# the open neighborhoods of the new degree-three centers, not a global rule.
g, emb, faces = sphere(parents["G14"])
h, p = 10, (2,11,12,6)
V = sorted(set(g)-{h})
F = [f for f in faces if h not in f]
N = {v:set(g[v])-{h} for v in V}
P = set(p)
assert all(p[(i+1)%4] in N[p[i]] for i in range(3)) and p[3] not in N[p[0]]
assert {frozenset((u,v)) for u in V for v in N[u]} == {
    frozenset((a,b)) for f in F for a in f for b in f if a!=b}

def core_maps(pat):
    c = dict(zip(p,pat))
    def visit():
        if len(c)==len(V):
            yield dict(c)
            return
        cand = [(len(ks),-len(N[v]),v,ks) for v in V if v not in c
                for ks in [sorted(set(range(4))-{c[w] for w in N[v] if w in c})]]
        _,_,v,ks = min(cand)
        for k in ks:
            c[v]=k
            yield from visit()
            del c[v]
    yield from visit()

def pocket_internals(pat):
    # q[0]=hub; q[1+i]=center of the hub triangle on rim edge i,i+1.
    for q in product(range(4),repeat=5):
        if (all(len({pat[i],pat[(i+1)%4],q[0]})==3 for i in range(4))
                and len(set(pat+q[1:]))>=3):
            yield q

def count_full(c, qs):
    seen = {v:{c[w] for w in N[v]} for v in V}
    seen[p[0]].add(c[p[3]])
    seen[p[3]].add(c[p[0]])
    assert all(len(s)>=2 for s in seen.values())
    deficient = sorted(v for v in V if len(seen[v])==2)
    # Condition on which deficient ports the pocket still fails to satisfy.
    groups = Counter()
    for q in qs:
        blocked = tuple(v for i,v in enumerate(p) if v in deficient
                        and {q[0],q[i+1],q[1+(i-1)%4]} <= seen[v])
        groups[tuple(sorted((set(deficient)-P)|set(blocked)))]+=1
    total=0
    for pending, multiplicity in groups.items():
        ways=0
        # A vertex still fails iff all incident old-center colors belong
        # to its two-color seen set. Intersect these events exactly.
        for m in range(1<<len(pending)):
            bad={v for i,v in enumerate(pending) if (m>>i)&1}
            ways+=(-1)**m.bit_count()*prod(
                len(set.intersection(set(range(4)),*(seen[v] for v in f if v in bad)))
                for f in F)
        assert ways>0
        total+=multiplicity*ways
    return total

def actual_example(c,qs):
    H=g.copy()
    H.remove_node(h)
    H.add_edge(p[3],p[0])
    x=max(g)+1
    d=dict(c)
    for i,f in enumerate(F):
        H.add_edges_from((x+i,v) for v in f)
        d[x+i],=set(range(4))-{c[v] for v in f}
    hub=x+len(F)
    q=next(q for q in qs if all(
        len({c[p[(i-1)%4]],c[p[(i+1)%4]],q[0],q[i+1],q[1+(i-1)%4]})>=3
        for i in range(4)))
    H.add_edges_from((hub,v) for v in p)
    d[hub]=q[0]
    for i in range(4):
        H.add_edges_from((hub+1+i,v) for v in (p[i],p[(i+1)%4],hub))
        d[hub+1+i]=q[1+i]
    histogram=Counter(len({d[w] for w in H[v]}) for v in H)
    assert all(len({d[w] for w in H[v]})>=min(3,H.degree(v)) for v in H)
    assert nx.check_planarity(H)[0]
    print("full witness: sorted surviving core",''.join(str(c[v]) for v in V),
          "old centers (lexicographically sorted face triples)",''.join(str(d[x+i]) for i in range(len(F))),
          "hub then 4 centers",''.join(map(str,q)),
          "vertices",len(H),"edges",H.number_of_edges(),"open-neighborhood histogram",sorted(histogram.items()))

answer=0
shown=False
for pat,mult in [((0,1,0,1),12),((0,1,0,2),24),((0,1,2,1),24)]:
    qs=list(pocket_internals(pat))
    maps=list(core_maps(pat))
    n=sum(count_full(c,qs) for c in maps)
    print("G14 tight example",pat,"pinned core maps",len(maps),"pinned full maps",n)
    answer+=mult*n
    if maps and not shown:
        actual_example(maps[0],qs)
        shown=True
print("G14 tight example total labeled colorings of complete near-triangulation:",answer)
```
