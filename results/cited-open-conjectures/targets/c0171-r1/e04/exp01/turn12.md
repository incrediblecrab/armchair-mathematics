```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as sp

# Refine the smallest-counterexample witness test: among counterexamples
# of minimum order, choose one of minimum size. Deleting a nonbridge
# edge cannot lower radius. Thus, unless the deletion is an even path,
# EVERY nonbridge edge must have strictly NEGATIVE R(G)-R(G-e).
def types(G):
    return Counter(tuple(sorted((G.degree[u], G.degree[v]))) for u,v in G.edges())

def exact(C):
    return sum(c/sp.sqrt(a*b) for (a,b),c in C.items())

P = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(P*P//q)

def sign(C, integer=0):
    z = P*integer + sum(c*unit(a*b) for (a,b),c in C.items())
    lo = z + sum(min(0,c) for c in C.values())
    hi = z + sum(max(0,c) for c in C.values())
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    return int(sp.sign(sp.simplify(exact(C)+integer)))

def edgegain(G,u,v):
    # Only the surviving edges incident to u or v change weight.
    d,e = G.degree[u],G.degree[v]
    C = Counter({tuple(sorted((d,e))):1})
    for x,y in ((u,v),(v,u)):
        a = G.degree[x]
        for z in G[x]:
            if z != y:
                b = G.degree[z]
                C[tuple(sorted((a,b)))] += 1
                C[tuple(sorted((a-1,b)))] -= 1
    return C

# Resolve the even-path exception globally. G is P_(2k) plus one
# chord. Apart from a cycle, it has a degree-three star extendible
# to a spanning tree, so 2rad <= 2k-1, i.e. rad <= k-1.
# At most two edges meet degree one and at most six meet degree
# three. With f(a,b)=(1/sqrt(a)-1/sqrt(b))^2 this gives Q < 13/25.
f = lambda a,b: (1/sp.sqrt(a)-1/sp.sqrt(b))**2
assert all(sp.simplify(sp.Rational(1,5)-f(1,d)).is_positive for d in (1,2,3))
assert sp.simplify(sp.Rational(1,50)-f(2,3)).is_positive
print("Even-path edge-deletion exception: cycle R=rad; otherwise",
      "R-rad > 1-(2/5+6/50)/2 =",1-(2*sp.Rational(1,5)+6*sp.Rational(1,50))/2)
chords = 0
for n in range(4,23,2):
    for u in range(n):
        for v in range(u+2,n):
            G = nx.path_graph(n)
            G.add_edge(u,v)
            cycle = u==0 and v==n-1
            r = nx.radius(G)
            C = types(G)
            assert sign(C,-r)==(0 if cycle else 1)
            if not cycle:
                # Check the stronger rational margin without floats.
                assert sign(Counter({p:50*c for p,c in C.items()}),-50*r-37)>0
            chords += 1
print("Exact chord checks (labeled path, specified chord):",chords)

# If G has NO bridges, choose an edge uv minimizing d_u*d_v.
# All other edges at u have weight <= w_uv, as do those at v.
# Removing uv therefore costs <w_uv/2 at EACH surviving star, since
# (d-1)*(sqrt(d/(d-1))-1) = sqrt(d-1)/(sqrt(d)+sqrt(d-1)) < 1/2.
# This rules out as smallest counterexamples ALL 2-connected witness
# cores, including unrestricted degree ratios and partial witnesses.
atlas = Counter()
for G in nx.graph_atlas_g():
    if len(G)<3 or not nx.is_connected(G) or list(nx.bridges(G)):
        continue
    prod = min(G.degree[u]*G.degree[v] for u,v in G.edges())
    for u,v in G.edges():
        if G.degree[u]*G.degree[v] == prod:
            C = edgegain(G,u,v)
            assert sign(C)>0
            H=G.copy()
            H.remove_edge(u,v)
            check=types(G)
            check.subtract(types(H))
            assert check==C
            atlas["minimum-product edges"]+=1
    atlas["bridgeless graphs"]+=1
print("Exact bridgeless audit:",dict(atlas))

# In the residual central-block-plus-paths case, normalize arm lengths.
# Restoring two vertices to ONE tip raises rad by at most one: if an
# old center is too far from the new tip, move one step toward it.
# For an arm of length >=4 the R gain is exactly one. From length 1
# to 3 it is >=1, since the base attachment has final degree d>=2.
# Each separate 1-to-2 extension costs >=1/2 in R, so two length-2
# arms can also be reduced simultaneously. The nontrivial base block
# survives, so none of these reductions produces an excluded path.
d = sp.symbols("d",positive=True)
one_to_two = 1/sp.sqrt(2) - (1-1/sp.sqrt(2))/sp.sqrt(d)
assert sp.simplify(one_to_two.subs(d,2)-sp.Rational(1,2))==0
assert sp.simplify(sp.diff(one_to_two,d)).is_positive
print("Residual arm lengths: all 0 or 1, with at most ONE length 2;",
      "exact gain for length 1 to 2 =",one_to_two)

# Does the partial-singleton-witness example from turn 10 also
# survive this nonbridge-edge test? Check every edge, not just
# representatives; certificate for the least-negative surviving edge.
def partial_cut(k):
    full=(1<<k)-1
    nodes={0,full}
    for i in range(k):
        x=0
        for j in range(k-1):
            x |= 1<<((i+j)%k)
            nodes.add(x)
    G=nx.Graph()
    for x in sorted(nodes):
        for i in range(k):
            y=x^(1<<i)
            if x<y and y in nodes:
                G.add_edge(x,y)
    clone=full+1
    for v in list(G[0]):
        G.add_edge(clone,v)
    for v in nodes:
        G.add_edge(v,("leaf",v))
    return G,nodes,clone

for k in (15,16,24):
    G,base,clone=partial_cut(k)
    bridges={frozenset(e) for e in nx.bridges(G)}
    best=None
    signs=Counter()
    for u,v in G.edges():
        if frozenset((u,v)) in bridges:
            continue
        C=edgegain(G,u,v)
        sg=sign(C)
        signs[sg]+=1
        if best is not None:
            compare=C.copy()
            compare.subtract(best)
        if best is None or sign(compare)>0:
            best=C
            bestedge=(u,v)
    E=Counter()
    target=set()
    for u,row in nx.all_pairs_shortest_path_length(G):
        ecc=max(row.values())
        E[ecc]+=1
        if ecc==k+1:
            far=[v for v,t in row.items() if t==ecc]
            if len(far)==1:
                target.add(far[0])
    tips={v for v in G if G.degree[v]==1}
    assert min(E)==k+1 and target==tips
    assert set(G)-set(nx.articulation_points(G))==tips|{clone}
    before=types(G)
    H=G.copy()
    H.remove_node(clone)
    clone_dif=before.copy()
    clone_dif.subtract(types(H))
    passed=sign(clone_dif)<0 and set(signs)=={-1}
    # Deleting the entire leaf layer preserves the core and costs
    # only one radius unit. Compute that reduction's exact surplus.
    core=G.subgraph(base|{clone})
    assert nx.radius(core)==k
    layer=before.copy()
    layer.subtract(types(core))
    assert sign(layer,-1)>0
    print("k",k,"order",len(G),"eccentricities",sorted(E.items()),
          "nonbridge gain signs",dict(signs),"maximum gain",sp.expand(exact(best)),
          "at edge (bitmask labels)",bestedge,"unwitnessed clone sign",sign(clone_dif),
          "passes BOTH local tests",passed,"R-r",sp.expand(exact(before)-k-1),
          "leaf-layer gain minus radius gain",sp.expand(exact(layer)-1),flush=True)
```
