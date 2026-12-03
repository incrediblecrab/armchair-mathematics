```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
import networkx as nx
import sympy as sp

# Can a deletion-minimal counterexample have maximum degree three,
# even at unbounded cycle rank? Enumerate the local degree patterns.
def inv(d):
    return 1/sp.sqrt(d)

@lru_cache(None)
def sign(x):
    s = sp.sign(sp.radsimp(sp.expand(x)))
    assert s in (-1, 0, 1)
    return int(s)

def delta(d, e, U, V):
    return (-inv(d*e) + (inv(d-1)-inv(d))*sum(map(inv, U))
            + (inv(e-1)-inv(e))*sum(map(inv, V)))

def check(d, e, allowed, expected_max):
    count = 0
    attained = False
    for U in combinations_with_replacement((1, 2, 3), d-1):
        for V in combinations_with_replacement((1, 2, 3), e-1):
            if allowed(U, V):
                v = sign(delta(d, e, U, V)-expected_max)
                assert v <= 0
                attained |= v == 0
                count += 1
    assert attained
    print((d, e), "patterns:", count, "max delta_R:", sp.simplify(expected_max))

# Another edge of the cycle leaves each endpoint. Consequently:
# 1. Its other neighbor has degree >=2.
# 2. Once (2,2) nonbridges are excluded, the other neighbor of a cyclic
#    degree-two vertex in a subcubic graph must have degree three.
# 3. Once (2,3) are excluded too, each cyclic neighbor has degree three.
check(2, 2, lambda U,V: min(U+V) >= 2, sp.sqrt(2)-sp.Rational(3,2))
check(2, 3, lambda U,V: U==(3,) and max(V)>=2,
      sp.Rational(1,2)+inv(2)-3*inv(6))
check(3, 3, lambda U,V: 3 in U and 3 in V and min(U+V)>=2, sp.S.Zero)
assert sign(sp.sqrt(2)-sp.Rational(3,2)) == -1
assert sign(sp.Rational(1,2)+inv(2)-3*inv(6)) == -1

# In a remaining graph every nonbridge therefore touches a leaf parent.
# In the graph consisting only of nonbridges, such a parent has degree
# at most two. Removing it lowers total cycle rank by at most one.
# Removing all leaf parents leaves no edges, so rank k <= leaf count L.
#
# Any spanning tree retains the L original leaves; at least L-2 of them
# lie off its diameter path. Growing the tree from that path, each leaf
# attachment at degree h<=2 gains at least sqrt(h+1)-sqrt(h):
# the h old neighbor inverse-square-root degrees sum to at most h.
# For k>=2 the tree credit, less k times the certified deletion cost,
# is at least base + (k-2)*slope. Trees of diameter <=2 are safe directly.
base = sp.sqrt(2)-sp.Rational(1,2)-sp.Rational(4,9)
slope = sp.sqrt(3)-sp.sqrt(2)-sp.Rational(2,9)
assert sign(base) == sign(slope) == 1
print("Subcubic residual for rank k>=2:", base, "+ (k-2)*(", slope, ")")

# Test high-rank examples meeting the local constraints. In the first
# family subdivide every prism edge once and give each subdivision a leaf.
# In the second, connect successive s-cycles by a bridge from port p of
# one to port 0 of the next. Give every unused cycle vertex a private leaf.
def prism(m):
    G = nx.Graph()
    i = 2*m
    for u, v in ([(j*m+a, j*m+(a+1)%m) for j in range(2) for a in range(m)]
                 + [(a, m+a) for a in range(m)]):
        G.add_edges_from(((u,i), (i,v), (i,i+1)))
        i += 2
    return G

def chain(k, s, p):
    G = nx.Graph()
    for j in range(k):
        G.add_edges_from((j*s+i, j*s+(i+1)%s) for i in range(s))
        if j:
            G.add_edge((j-1)*s+p, j*s)
    for u in range(k*s):
        if G.degree[u] == 2:
            G.add_edge(u, k*s+u)
    return G

@lru_cache(None)
def edge_sign(d, e, U, V):
    return sign(delta(d, e, U, V))

stats = Counter()
best = None
def test(G, params):
    global best
    name = params[0]
    stats[name, "tested"] += 1
    bridges = {frozenset(e) for e in nx.bridges(G)}
    nonbridges = [(u,v) for u,v in G.edges if frozenset((u,v)) not in bridges]
    k = G.number_of_edges()-len(G)+1
    leaves = sum(d==1 for _,d in G.degree)
    assert max(dict(G.degree).values()) == 3 and k >= 12
    for u,v in nonbridges:
        U = tuple(sorted(G.degree[w] for w in G[u] if w!=v))
        V = tuple(sorted(G.degree[w] for w in G[v] if w!=u))
        assert edge_sign(G.degree[u], G.degree[v], U, V) > 0
    assert k <= leaves
    stats[name, "all_delta_positive"] += 1
    r = nx.radius(G, usebounds=True)
    for u,v in nonbridges:
        G.remove_edge(u,v)
        rr = nx.radius(G, usebounds=True)
        G.add_edge(u,v)
        assert rr >= r
        if rr > r:
            return
    stats[name, "survived"] += 1
    pairs = Counter(tuple(sorted((G.degree[u],G.degree[v]))) for u,v in G.edges)
    M = sp.simplify(1-r+sum(h*inv(a*b) for (a,b),h in pairs.items()))
    if sign(M) < 0:
        stats[name, "negative"] += 1
    if best is None or sign(M-best[0]) < 0:
        best = M, params, k, leaves, r, dict(pairs), dict(Counter(nx.eccentricity(G).values()))

for m in (11, 12, 15, 16, 23, 24, 31):
    test(prism(m), ("prism",m))
for k in (12, 13, 16, 20):
    for s in (4, 5, 6, 7, 8):
        for p in range(2, s//2+1):
            test(chain(k,s,p), ("chain",k,s,p))

print("High-rank tests:", sorted(stats.items()))
print("Least survivor: M, parameters, rank, leaves, radius, degree pairs, eccentricities")
print(best)
```
