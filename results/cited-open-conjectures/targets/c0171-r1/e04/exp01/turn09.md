```python
from collections import Counter
from itertools import product
from math import isqrt
import networkx as nx
import sympy as sp

# Test the cut-vertex case of the same witness hypothesis. Suppose EVERY
# non-cut vertex is the unique farthest vertex of some center. We allow
# the witnesses to be arbitrary; no antipodal automorphism is imposed.
#
# All centers lie in one block B: at a cut z, a vertex in a component
# not uniquely tallest from z has eccentricity > ecc(z), so centers
# cannot lie on both sides. There are >=2 centers since there are >=2
# non-cut vertices with distinct witnesses. The block-cut tree now
# gives a block containing all centers.
#
# At each b in B, all shortest paths from centers to the exterior
# attached at b pass through b. Hence at most ONE exterior non-cut
# vertex there can be witnessed (it must be uniquely deepest). A
# spanning tree of the attachment rooted at b has only one possible
# non-root leaf: any such leaf is non-cut in G. The attachment is a
# path, since any chord allows a branching spanning tree or a
# different leaf. Thus each b carries a pendant path of length L[b]>=0.
#
# There are now exactly |B| non-cut tips, counting b itself if L[b]=0
# (the bridge-block case is checked separately below). All B vertices
# must be centers, each with a unique farthest tip, bijectively.
# In the matrix d_B(x,y)+L[y], each row has unique maximum r, in a
# different column. Consequently each column has unique maximum r as
# well: ecc_B(y)=r-L[y] and the base farthest map is a permutation.
# Adjacent vertices cannot have different base eccentricities: the
# farther vertex's maximizer would also maximize the nearer one's row.
# Thus L is CONSTANT, and B has a mutual unique-farthest pairing.
def profile(G):
    dist = dict(nx.all_pairs_shortest_path_length(G))
    ecc = {v:max(row.values()) for v,row in dist.items()}
    r = min(ecc.values())
    far = {v:tuple(w for w,t in row.items() if t == ecc[v])
           for v,row in dist.items()}
    return r,ecc,far

def classify(G):
    n = len(G)
    r,ecc,far = profile(G)
    cuts = set(nx.articulation_points(G))
    noncut = set(G)-cuts
    centers = {v for v in G if ecc[v]==r}
    targets = {far[v][0] for v in centers if len(far[v])==1}
    if not noncut <= targets:
        return None
    if not cuts:
        assert len(centers)==n and len(targets)==n
        assert all(far[far[v][0]]==(v,) for v in G)
        return "paired base",n,0
    blocks = [b for b in nx.biconnected_components(G) if centers <= b]
    assert len(blocks)==1
    B = blocks[0]
    assert centers==B and len(B)==len(noncut)
    base = G.subgraph(B)
    lengths = []
    remaining = set(G)-B
    for b in B:
        prev = None
        x = b
        ell = 0
        while True:
            out = [v for v in G[x] if v not in B and v!=prev]
            assert len(out)<=1
            if not out:
                break
            prev,x = x,out[0]
            remaining.remove(x)
            ell += 1
        assert x in noncut
        lengths.append(ell)
    assert not remaining and min(lengths)==max(lengths)>0
    s,eb,fb = profile(base)
    assert set(eb.values())=={s} and r==s+lengths[0]
    assert all(len(fb[x])==1 and fb[fb[x][0]]==(x,) for x in B)
    if len(B)==2:
        assert n%2==0 and nx.is_tree(G) and max(dict(G.degree()).values())==2
        return "even path",2,lengths[0]
    return "uniform arms",len(B),lengths[0]

counts = Counter()
for G in nx.graph_atlas_g():
    if len(G)>=2 and nx.is_connected(G):
        ans = classify(G)
        counts[ans[0] if ans else "not all witnessed"] += 1
print("All connected atlas graphs, orders 2..7:",dict(counts))
trees = Counter()
for n in range(3,15):
    for G in nx.nonisomorphic_trees(n):
        ans = classify(G)
        assert bool(ans)==(n%2==0 and max(dict(G.degree()).values())==2)
        trees["tested"]+=1
        trees["all non-cut witnessed"]+=int(bool(ans))
print("All nonisomorphic trees, orders 3..14:",dict(trees))

edges = [(0,5),(0,7),(0,9),(1,3),(1,4),(1,6),(1,8),(2,4),(2,7),
         (2,8),(3,5),(3,6),(3,9),(4,7),(4,9),(5,6),(5,8),(6,8),(7,9)]
B0 = nx.Graph(edges)
def arms(B,L):
    G = B.copy()
    next_id = max(B)+1
    for b,t in zip(sorted(B),L):
        if t:
            nx.add_path(G,[b]+list(range(next_id,next_id+t)))
            next_id += t
    return G

def types(G):
    return Counter(tuple(sorted((G.degree[u],G.degree[v]))) for u,v in G.edges())

def exact(C):
    return sum(c/sp.sqrt(u*v) for (u,v),c in C.items())

# Independent fast test on nonuniform attachments. A non-base vertex
# cannot be a center if another arm ties or dominates its own height,
# but can be a center on a long dominant arm. Include those centers
# explicitly: from depth j on arm i the largest distances are to tips;
# the own tip is L[i]-j, and the others have distances j+d(i,b)+L[b].
def arm_witnesses(D,L):
    best = None
    targets = set()
    for i,di in enumerate(D):
        for j in range(L[i]+1):
            row = [j+d+t if b!=i else L[i]-j for b,(d,t) in enumerate(zip(di,L))]
            e = max(row)
            if best is None or e<best:
                best = e
                targets.clear()
            if e==best and row.count(e)==1:
                targets.add(row.index(e))
    return len(targets)==len(L)

for raw,choices in ((nx.cycle_graph(4),4),(nx.cycle_graph(6),3),
                    (nx.cycle_graph(5),3),(nx.hypercube_graph(3),3),(B0,2)):
    B = nx.convert_node_labels_to_integers(raw)
    n = len(B)
    D = [list(nx.single_source_shortest_path_length(B,i)[j] for j in range(n))
         for i in range(n)]
    paired = classify(B) is not None
    passed = []
    for L in product(range(choices), repeat=n):
        got = arm_witnesses(D,L)
        assert got == (paired and min(L)==max(L))
        if got:
            passed.append(L[0])
    print("base n,m =", (n,B.number_of_edges()),"arm vectors tested",choices**n,
          "all-witnessed common lengths",passed)

# For |B|=b>=4 the uniform arm case cannot first violate the conjecture,
# even with UNBOUNDED degree ratio. Peel one tip per arm. In each
# singleton deletion the neighbor has degree <=b and the current
# minimum degree is >=1, hence gain >= 1/(2 sqrt(b)). Total gain
# >=sqrt(b)/2>=1, paying the radius drop of exactly one. The final
# base is 2-connected, not an excluded path.
for base in (nx.cycle_graph(4), B0, nx.convert_node_labels_to_integers(nx.hypercube_graph(4))):
    b = len(base)
    prev = base
    for ell in (1,2,3):
        G = arms(base,[ell]*b)
        assert classify(G)==("uniform arms",b,ell)
        gain = types(G)
        gain.subtract(types(prev))
        gain_expr = sp.expand(exact(gain))
        assert sp.simplify(gain_expr-sp.sqrt(b)/2).is_nonnegative
        assert nx.radius(G)==nx.radius(prev)+1
        if base is B0:
            print("Irregular nonautomorphic base, arm length",ell,
                  "n",len(G),"eccentricities", sorted(Counter(nx.eccentricity(G).values()).items()),
                  "edge types",sorted(types(G).items()),"R increment",gain_expr)
        prev = G
print("Cut-graph conclusion: apart from even paths, all-noncut-witnessed graphs "
      "with a cut reduce to a smaller non-path base without decreasing R-rad "
      "when the arms are restored.")
```
