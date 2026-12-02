```python
from collections import Counter
from fractions import Fraction as Z
from math import isqrt
import random
import networkx as nx

# Exact arithmetic in the Q-vector space spanned by squarefree radicals.
def root(n):
    k, r = 2, 1
    while k*k <= n:
        while n % (k*k) == 0:
            n //= k*k
            r *= k
        k += 1
    return n, r

def put(x, n, coeff):
    p, r = root(n)
    x[p] += coeff*r

def clean(x):
    return {p:a for p,a in sorted(x.items()) if a}

def enclosure(x):
    S = 1 << 64
    lo = hi = 0
    for p,a in x.items():
        z = isqrt(p*S*S)
        w = z + (z*z != p*S*S)
        lo += a*(z if a >= 0 else w)
        hi += a*(w if a >= 0 else z)
    return Z(lo,S), Z(hi,S)

# On the shortest mask let B be all degree >=3 vertices. Direct below
# means a direct B--B edge. A returning thread has two distinct B-neighbors
# outside B (the two endpoints of its internal edge).
def audit(b, direct, long_edges, returns, pendants):
    G = nx.Graph()
    G.add_nodes_from(range(b))
    G.add_edges_from(direct)
    D = G.copy()
    for u,v in long_edges:
        x = len(G)
        G.add_edges_from([(u,x),(x,v)])
    for u in returns:
        x = len(G)
        G.add_edges_from([(u,x),(x,x+1),(x+1,u)])
    for u,sub in pendants:
        x = len(G)
        G.add_edge(u,x)
        if sub:
            G.add_edge(x,x+1)
    d = dict(G.degree())
    B = set(range(b))
    assert B == {v for v in G if d[v]>=3} and nx.is_connected(G)
    a, c, t, h = len(direct), nx.number_connected_components(D), len(returns), len(pendants)
    beta = a-b+c
    J = nx.Graph()
    J.add_edges_from((u,v) for u in B for v in G[u])
    assert nx.is_connected(J)
    F = len(J)-b-c-1
    assert F == len(long_edges)+2*t+h-c-1

    # LHS = F-Q computed from the actual graph edges.
    lhs = Counter({1:Z(F-len(G))})
    for p,m in Counter(d[u]*d[v] for u,v in G.edges()).items():
        put(lhs,p,Z(2*m,p))

    # Independent core formula:
    # sum_B (sqrt(2d)-2) - 1 + t - beta
    # + sum_direct (1-sqrt(2/d_u))(1-sqrt(2/d_v))
    # + sum_pendant [sqrt(2)-1 if subdivided, (2-sqrt(2))/sqrt(d_u) if direct].
    rhs = Counter({1:Z(-2*b-1+t-beta)})
    for v in B:
        put(rhs,2*d[v],1)
    for u,v in direct:
        rhs[1] += 1
        put(rhs,2*d[u],Z(-1,d[u]))
        put(rhs,2*d[v],Z(-1,d[v]))
        put(rhs,d[u]*d[v],Z(2,d[u]*d[v]))
    for u,sub in pendants:
        if sub:
            put(rhs,2,1)
            rhs[1] -= 1
        else:
            put(rhs,d[u],Z(2,d[u]))
            put(rhs,2*d[u],Z(-1,d[u]))
    assert clean(rhs) == clean(lhs)

    # u=sqrt(6)-2, w=(1-sqrt(2/3))^2, 2u+3w=1.
    # Since each direct-edge bonus is >= w, if 2a<=3(b-c),
    # then F-Q >= u*c-1 + sum_B (sqrt(2d)-sqrt(6)).
    # In particular max d>=5 gives the size-independent floor sqrt(10)-3.
    floor = Counter({1:Z(-2*c-1)})
    put(floor,6,c-b)
    for v in B:
        put(floor,2*d[v],1)
    sparse = 2*a <= 3*(b-c)
    if sparse:
        diff = lhs.copy()
        diff.subtract(floor)
        assert not clean(diff) or enclosure(clean(diff))[0] >= 0
        if max(d.values()) >= 5:
            assert enclosure(lhs)[0] > 0
    return sparse, F, clean(lhs)

rng = random.Random(261103879)
counts = Counter()
for i in range(400):
    b = rng.randrange(3,60)
    pairs = [(rng.randrange(v),v) for v in range(1,b)]
    direct, long_edges = set(), []
    for u,v in pairs:
        if rng.randrange(4):
            direct.add((u,v))
        else:
            long_edges.append((u,v))
    for _ in range(rng.randrange(2*b+1)):
        u,v = sorted(rng.sample(range(b),2))
        if rng.randrange(4) and (u,v) not in direct:
            direct.add((u,v))
        else:
            long_edges.append((u,v))
    returns = [rng.randrange(b) for _ in range(rng.randrange(5))]
    pendants = [(0,rng.randrange(2)) for _ in range(rng.randrange(3,35))]
    deg = Counter(u for pair in list(direct)+long_edges for u in pair)
    deg.update(returns*2)
    deg.update(u for u,_ in pendants)
    for u in range(b):
        pendants.extend((u,rng.randrange(2)) for _ in range(max(0,3-deg[u])))
    sparse,F,gap = audit(b,direct,long_edges,returns,pendants)
    counts["identity"] += 1
    counts["sparse-floor applicable"] += sparse
    counts["all-branch witness negative"] += enclosure(gap)[1] < 0

# Component count in the sparsity condition matters: K4 blocks (direct)
# joined in a path by length-two threads. Dense direct components make
# taking ALL branches poor, but one selected vertex per block suffices.
for k in (3,17,101):
    direct = {(4*i+j,4*i+l) for i in range(k) for j in range(4) for l in range(j+1,4)}
    long_edges = [(4*i,4*i+4) for i in range(k-1)]
    sparse,F,gap = audit(4*k,direct,long_edges,[],[])
    # Choose the non-port vertex 4i+1 in each block. Neighborhoods
    # are precisely the disjoint four-vertex blocks; each scores 1.
    localgap = gap.copy()
    localgap[1] = localgap.get(1,0) + k-F
    assert F == -2 and enclosure(localgap)[0] > 0
    print("direct K4 blocks",k,"F(all branches)",F,"F(disjoint stars)",k,
          "exact F(stars)-Q, keyed by squarefree radicand",clean(localgap))

print(dict(counts))
print("sparse-direct sufficient condition: 2a <= 3(b-c), Delta >= 5; floor sqrt(10)-3")
```
