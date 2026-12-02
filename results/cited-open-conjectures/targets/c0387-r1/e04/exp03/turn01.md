```python
from pathlib import Path
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from math import comb
import importlib.util
import networkx as nx

print("Local catalogue candidates:", [str(p) for p in Path(".").glob("**/*")
      if p.is_file() and any(k in p.name.lower() for k in ("fano", "obro", "oebro", "smooth", "polydb", "grdb"))][:80])
print("Catalogue-capable packages:", [s for s in ("sage", "sageall", "polymake", "cytools", "ppl")
      if importlib.util.find_spec(s) is not None])

# Six-dimensional catalogue members reconstructed without a catalogue file:
# a triangular base with a twist u in 2Q, Q a free sum of two smooth Fano polygons.
polys = {
    "D": [(1,0),(0,1),(-1,0),(0,-1)],
    "F": [(1,0),(1,1),(0,1),(-1,-1)],
    "P": [(1,0),(1,1),(0,1),(-1,0),(-1,-1)],
    "H": [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]}
def cycle(p):
    for i, a in enumerate(p):
        b = p[(i+1)%len(p)]
        assert a[0]*b[1]-a[1]*b[0] == 1
        n = (b[1]-a[1], a[0]-b[0])
        assert [j for j,z in enumerate(p) if sum(x*y for x,y in zip(z,n)) >= 1] == sorted((i,(i+1)%len(p)))
        yield (i,(i+1)%len(p)), n
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def rank(rows):
    a = [list(r) for r in rows]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None: continue
        a[k],a[i] = a[i],a[k]
        for i in range(k+1,len(a)):
            q = a[i][j]
            if q: a[i] = [a[k][j]*x-q*y for x,y in zip(a[i],a[k])]
        k += 1
        if k == len(a): break
    return k
def det(rows):
    a = [list(r) for r in rows]
    sign = prev = 1
    for j in range(len(a)-1):
        i = next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None: return 0
        if i != j:
            sign = -sign
            a[i],a[j] = a[j],a[i]
        p = a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                num = p*a[i][k]-a[i][j]*a[j][k]
                assert num % prev == 0
                a[i][k] = num//prev
        prev = p
    return sign*a[-1][-1]
def hg(facets,d):
    faces = {c for F in facets for j in range(d+1) for c in combinations(sorted(F),j)}
    f = Counter(map(len,faces))
    h = tuple(sum((-1)**(j-i)*comb(d-i,j-i)*f[i] for i in range(j+1)) for j in range(d+1))
    assert h == h[::-1]
    g = []
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*v for i,v in enumerate(g)))
    return h,tuple(g)
def forced(A,edges):
    groups = defaultdict(list)
    for i,j in combinations_with_replacement(range(len(A)),2):
        groups[plus(A[i],A[j])].append((i,j))
    graph = nx.empty_graph(len(A))
    for pairs in groups.values():
        fixed = pairs if len(pairs)==1 else [(i,j) for i,j in pairs if i==j or (i,j) in edges]
        if len(fixed)>1: return None
        if fixed and fixed[0][0]!=fixed[0][1]: graph.add_edge(*fixed[0])
    return graph

rows = []
for k,l in combinations_with_replacement(polys,2):
    B,C = polys[k],polys[l]
    m,n = len(B),len(C)
    if m+n+3<=12: continue
    Q = [(0,)*4]+[b+(0,0) for b in B]+[(0,0)+c for c in C]
    qfac = [(tuple([1+i for i in I]+[1+m+j for j in J]),v+w)
            for I,v in cycle(B) for J,w in cycle(C)]
    T = (1+m+n,2+m+n,3+m+n)
    facets = [F+E for F,_ in qfac for E in combinations(T,2)]
    edges = {tuple(sorted(E)) for F in facets for E in combinations(F,2)}
    h,g = hg(facets,6)
    for u in sorted({plus(a,b) for a,b in combinations_with_replacement(Q,2)}):
        rows.append((k+l,Q,qfac,T,edges,h,g,u))

tot = Counter()
by = defaultdict(Counter)
example = None
for start in range(0,len(rows),256):
    batch = Counter()
    for name,Q,qfac,T,edges,h,g,u in rows[start:start+256]:
        # Each q-facet normal v extends to three facet normals of the hull:
        # two triangular rays attain 1, the remaining one attains v.u-2 < 1.
        # Each resulting ray facet is a block-triangular lattice basis.
        assert max(dot(v,u) for _,v in qfac)<=2
        A = [q+(0,0) for q in Q]+[(0,)*4+(1,0),(0,)*4+(0,1),u+(-1,-1)]
        if min(g)>=0:
            status = "nonnegative"
        else:
            G = forced(A,edges)
            if G is None: status = "winner conflict"
            elif any(len(K)>7 or rank([A[i]+(1,) for i in K])<len(K) for K in nx.find_cliques(G)):
                status = "dependent forced clique"
            else:
                F,v = min(qfac,key=lambda z: dot(z[1],u))
                K = F+T
                assert all(G.has_edge(i,j) for i,j in combinations(K,2))
                vol = abs(det([A[i]+(1,) for i in K]))
                assert vol == 3-dot(v,u) and vol>1
                status = "passed forced rank; nonunit forced simplex"
                if example is None or (example[0]!="HH" and name=="HH"):
                    example = (name,u,h,g,K,vol,[A[i] for i in K])
        by[name][status]+=1
        batch[status]+=1
    tot.update(batch)
    print("batch",start//256+1,dict(batch))
print("parameter counts (not isomorphism counts)",dict(tot))
for k,v in by.items(): print(k,dict(v))
print("independent-clique witness (blocks,u,h,gamma,indices,det,coordinates):",example)
```
