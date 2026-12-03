```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as sp

# Localize the singleton test: if T is nonempty, every v in T has
# degree >=2, and at most TWO outside vertices neighbor T, then some
# v in T has strictly positive deletion gain. No global degree bound.
#
# Write w_u=sum_{j~u}1/sqrt(d_u*d_j). In twice the sum of deletion
# gains over T, AM-GM charges u, for each deleted neighbor v, at most
# (w_u-w_uv)/(d_u-1). An outside vertex z therefore costs at most
# 1/sqrt(d_z) per incident edge into T (zero cost if d_z=1).
#
# For u in T let b count its outside neighbors, d its degree. After
# internal charges, its edges into T have coefficient 1+b/(d-1);
# its edges to the outside have coefficient 1+(b-1)/(d-1).
# Let t count vertices of T with at least one neighbor in T. The
# latter vertices have degree <=t+1. Thus the internal contribution
# from u is >=h/sqrt(t+1); on each outside edge its contribution is
# k/sqrt(d_z), with h,k below.
d,b = sp.symbols("d b", positive=True)
h = (d-b)*(1+b/(d-1))/sp.sqrt(d)
k = (1+(b-1)/(d-1))/sp.sqrt(d)
assert sp.cancel(h*sp.sqrt(d) - (d-b*(b-1)/(d-1))) == 0

# Cauchy-Schwarz at each outside vertex, then over the <=2 vertices,
# bounds the unpaid outside charge by sqrt(2 sum b*(1-k)_+^2).
# Vertices not counted in t have d=b=2 and k=sqrt(2)>1; if t=0
# these vertices alone give strict gain. Otherwise t>=2.
assert sp.simplify(k.subs({d:2,b:2})-sp.sqrt(2)) == 0
checked = 0
for D in range(2,16):
    for B in range(min(2,D-1)+1):
        H,K = (x.subs({d:D,b:B}) for x in (h,k))
        slack = 2*H-1-3*B*sp.Max(0,1-K)**2
        assert sp.simplify(slack).is_positive, (D,B,slack)
        checked += 1
# d>=16: h>=4-2/(15*4); 3b*(1-k)_+^2<=6.
assert 2*(4-sp.Rational(1,30))-1 > 6
# Now 2 sum b*(1-k)_+^2 < (2/3)*(2 sum h-t)
# <= (2/3)*(sum h)^2/t <= (sum h)^2/(t+1).
print("Two-boundary singleton lemma:",checked,
      "finite local cases; d>=16 certified by 2*(4-1/30)-1 > 6.")

def types(G):
    return Counter(tuple(sorted((G.degree[u],G.degree[v]))) for u,v in G.edges())

def exact(C):
    return sum(c/sp.sqrt(a*b) for (a,b),c in C.items())

P = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(P*P//q)

def sign(C):
    z = sum(c*unit(a*b) for (a,b),c in C.items())
    lo = z+sum(min(0,c) for c in C.values())
    hi = z+sum(max(0,c) for c in C.values())
    if lo>0 or hi<0:
        return 1 if lo>0 else -1
    return int(sp.sign(sp.simplify(exact(C))))

def diff(G,C,v):
    H = G.copy()
    H.remove_node(v)
    out = C.copy()
    out.subtract(types(H))
    return out

def witnesses(G):
    centers = []
    far = {}
    ecc = {}
    for u,row in nx.all_pairs_shortest_path_length(G):
        ecc[u] = max(row.values())
        far[u] = [v for v,t in row.items() if t==ecc[u]]
    r = min(ecc.values())
    centers = {u for u in G if ecc[u]==r}
    return centers,{far[u][0] for u in centers if len(far[u])==1},Counter(ecc.values())

atlas = Counter()
for G in nx.graph_atlas_g():
    n = len(G)
    if n<2 or not nx.is_connected(G):
        continue
    C = types(G)
    signs = [sign(diff(G,C,v)) for v in range(n)]
    pos = sum(1<<v for v in G if signs[v]>0)
    live = sum(1<<v for v in G if G.degree[v]>=2)
    adj = [sum(1<<v for v in G[u]) for u in range(n)]
    N = [0]*(1<<n)
    for S in range(1,1<<n):
        bit = S & -S
        N[S] = N[S^bit] | adj[bit.bit_length()-1]
        if S & ~live or (N[S] & ~S).bit_count()>2:
            continue
        atlas["eligible sets T"] += 1
        assert S & pos
    cuts = set(nx.articulation_points(G))
    if not cuts:
        continue
    blocks = list(nx.biconnected_components(G))
    for B in blocks:
        ports = B & cuts
        if len(B)>=3 and len(ports) in (1,2):
            q = sum(signs[v]>0 for v in B-ports)
            assert q >= 3-len(ports)
            atlas[f"nontrivial blocks with {len(ports)} cut vertices"] += 1
    centers,hit,_ = witnesses(G)
    if not {v for v in G if v not in cuts and signs[v]>=0} <= hit:
        continue
    atlas["cut graphs passing exact witness test"] += 1
    roots = [B for B in blocks if centers <= B]
    assert len(centers)>=2 and len(roots)==1
    root = roots[0]
    assert all(len(B)==2 for B in blocks if B!=root)
    assert all(G.degree[v]<=2 for v in set(G)-root)
    assert all(sum(v not in root for v in G[u])<=1 for u in root)
print("Exhaustive atlas audit:",dict(atlas))

# Structural consequence for a smallest counterexample WITH a cut:
# each terminal block supplies an eligible non-cut vertex (a leaf, or
# use T=block minus its port). Hence >=2 distinct witnesses exist.
# All centers lie in one block B: a cut vertex cannot have centers in
# two different components of its deletion. Indeed at least one of
# those components leaves an eccentric vertex of the cut outside it.
# From centers in B, at most one exterior vertex can be witnessed
# through any given b in B: it must be uniquely deepest from b.
# A nontrivial terminal block has TWO eligible non-cut vertices:
# exclude its port AND any prescribed other vertex and apply the lemma.
# Thus exterior terminal blocks are pendant edges. No exterior branch
# can fork (two terminal blocks); no nontrivial two-port block can lie
# along it (the lemma gives another eligible vertex besides its leaf).
# Every exterior attachment is therefore a SINGLE PATH, even when
# Delta>4*delta. Only full eligibility forced these paths to be uniform.

# Test that last distinction with a partial-witness cut graph. Start
# with the cyclic-interval graph, duplicate the empty-set pole, then
# attach one private leaf to every base vertex EXCEPT the new copy.
def cut_example(k):
    full = (1<<k)-1
    masks = {0,full}
    for i in range(k):
        x = 0
        for j in range(k-1):
            x |= 1<<((i+j)%k)
            masks.add(x)
    G = nx.Graph()
    for x in masks:
        for i in range(k):
            y = x^(1<<i)
            if x<y and y in masks:
                G.add_edge(x,y)
    clone = full+1
    for v in list(G[0]):
        G.add_edge(clone,v)
    for x in masks:
        G.add_edge(x,("leaf",x))
    return G,clone,masks

def clonegain(k):
    return sp.sqrt(sp.Rational(k,5))-k*(sp.Rational(1,2)-1/sp.sqrt(5))*(
        1+2/sp.sqrt(5)+1/sp.sqrt(k+1))

first = next(k for k in range(4,40) if sp.simplify(clonegain(k)).is_negative)
for k0 in (first-1,first):
    G,clone,masks = cut_example(k0)
    centers,hit,ecc = witnesses(G)
    leaves = {v for v in G if G.degree[v]==1}
    cuts = set(nx.articulation_points(G))
    assert centers==masks|{clone} and hit==leaves
    assert set(G)-cuts==leaves|{clone}
    C = types(G)
    dg = diff(G,C,clone)
    assert sp.simplify(exact(dg)-clonegain(k0))==0
    assert (sign(dg)<0)==(k0==first)
    r = min(ecc)
    assert r==k0+1 and sign(Counter({**C,(1,1):-r}))>0
    print("Nonuniform arms k =",k0,"n =",len(G),"eccentricities",sorted(ecc.items()),
          "edge types",sorted(C.items()),"R-r =",sp.expand(exact(C)-r),
          "unwitnessed non-cut clone gain =",sp.expand(exact(dg)),
          "passes singleton witness test =",sign(dg)<0,flush=True)
```
