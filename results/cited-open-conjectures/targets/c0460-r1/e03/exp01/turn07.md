```python
from collections import Counter
from functools import lru_cache

import networkx as nx
import sympy as sp

# Test whether one constant multiplier works for ALL maximum degrees q.
# Setup from the bridge reduction: a bridgeless core, with at most one
# pendant path of length 1 or 2 per root. In a minimum-edge failure the
# roots are distinct: rad>=3, so if two such paths share a root, a vertex
# at distance >=3 from that root lies outside both. Deleting the shorter
# tip then preserves radius (the longer tip witnesses distances from
# outside its branch; the distant vertex witnesses them from inside).

half = sp.Rational(1, 2)
x = sp.symbols("x", real=True)
envelope = sp.Rational(4, 27)
assert sp.expand(envelope - x*(1-x)**2 - (x-sp.Rational(1,3))**2*(sp.Rational(4,3)-x)) == 0

# inv(d)=1/sqrt(d), A_d=inv(d-1)-inv(d).
# beta_d=1/2-(d-1)*A_d/inv(d). With x=sqrt((d-1)/d),
# (d-1)*A_d/inv(d) = x/(1+x), and beta_d >= 1/(8d).
lam = sp.cancel(x**2/(1-x**2)*(1/x-1))
assert sp.cancel(lam-x/(1+x)) == 0
assert sp.cancel(half-lam-(1-x**2)/(2*(1+x)**2)) == 0

# Let U,V sum inverse square roots of core and pendant neighbor degrees
# at a vertex of total degree d, core degree c, and b=d-c pendant paths.
# Summing deletion changes over ALL core edges gives exactly correction-loss.
d,c,A,t,U,V = sp.symbols("d c A t U V")
beta = half-(d-1)*A/t
loss = beta*t*U
correction = A*(c*V-(d-c)*U)
direct = A*(c*(U+V)-U)-half*t*U
assert sp.expand(direct-correction+loss) == 0

# For a core edge with degrees d<=e<=q put x=sqrt(d/e).
# Its H contribution divided by beta_d/sqrt(de) is at most
# 8*d*(1-x)^2/x = 8*e*x*(1-x)^2 <= (32/27)*q.
# Thus H_core <= (32/27)*q*loss, summing over vertices.
core_multiplier = 8*envelope

# Strip every tip, then reattach them one by one. Write g for the actual
# R gained on reattaching a tip. At a length-one root, b=1, V=1, and
# g=t-A*U', where U' uses the current neighbor degrees. Each core
# neighbor has lost at most one edge, hence U'<=2U. Consequently
# g-2*correction = [t-2(d-1)A] + A*(2U-U') >= 0.
Up = sp.symbols("Up")
assert sp.expand(t-A*Up-2*A*(d-1-U) - (t-2*(d-1)*A+A*(2*U-Up))) == 0

# For length two, V=1/sqrt(2), g=V-(1-V)*t. Now
# 2*correction <= 2*A*(d-1)*V <= t*V <= g, since t<=V.
assert sp.expand(V-(1-V)*t-t*V-(V-t)) == 0

# Every attachment has g >= sqrt(h+1)-sqrt(h) >= 1/(2*sqrt(q)),
# with h the parent's pre-attachment degree. Both path lengths contribute
# at most (1-1/sqrt(q))^2 to H: splitting at 1/sqrt(2) only reduces
# squared differences. Setting x=1/sqrt(q) gives H_path/(q*g)
# <= 2*x*(1-x)^2 <= 8/27.
path_multiplier = 2*envelope
total_multiplier = core_multiplier/2 + path_multiplier
assert total_multiplier == sp.Rational(8,9)
print("Universal multipliers: H_core/(q*loss) <=", core_multiplier,
      "; H_paths/(q*sum_g) <=", path_multiplier)

# Cross-check all accounting against full edge deletions and actual
# leaf additions, without using the local change formula to compute R.
@lru_cache(None)
def inv(i):
    return 1/sp.sqrt(i)

def R(G):
    products = Counter(G.degree[u]*G.degree[v] for u,v in G.edges)
    return sum((n*inv(p) for p,n in products.items()), sp.S.Zero)

def nonnegative(z):
    z = sp.expand(z)
    s = sp.sign(z)
    assert s in (-1,0,1), z
    return s >= 0

def check(C, lengths):
    G = C.copy()
    tips = []
    new = max(G)+1
    for v,l in lengths.items():
        w = v
        for _ in range(l):
            G.add_edge(w,new)
            w,new = new,new+1
        tips.append((v,w))
    q = max(dict(G.degree).values())
    old = R(G)
    Hc = sp.S.Zero
    L = sp.S.Zero
    corr = {}
    deltas = []
    for v in C:
        d = G.degree[v]
        A = inv(d-1)-inv(d)
        U = sum(inv(G.degree[w]) for w in C[v])
        b = int(v in lengths)
        V = inv(lengths[v]) if b else 0
        L += (inv(d)/2-(d-1)*A)*U
        corr[v] = A*(C.degree[v]*V-b*U)
    for u,v in C.edges:
        Hc += (inv(G.degree[u])-inv(G.degree[v]))**2
        G.remove_edge(u,v)
        deltas.append(R(G)-old)
        G.add_edge(u,v)
    assert sp.expand(sum(deltas)-sum(corr.values())+L) == 0
    assert nonnegative(core_multiplier*q*L-Hc)
    Hp = len(G)-2*old-Hc
    for order in (tips, tips[::-1]):
        T = G.copy()
        T.remove_nodes_from(w for _,w in tips)
        initial = prev = R(T)
        for v,w in order:
            parent, = G[w]
            T.add_edge(parent,w)
            cur = R(T)
            assert nonnegative(cur-prev-2*corr[v])
            prev = cur
        assert nonnegative(path_multiplier*q*(old-initial)-Hp)
    print("Direct check: q, rank, nonbridge deletions, pendant paths =",
          q, C.number_of_edges()-len(C)+1, len(deltas), len(tips))

C = nx.cycle_graph(14)
C.add_edges_from((0,j) for j in (2,4,6,8,10,12))
check(C, {0:1, 2:2, 5:1, 6:2, 13:1})
check(nx.complete_bipartite_graph(4,11), {0:1, 1:2, 5:1, 8:2})
C = nx.complete_bipartite_graph(2,29)
C.add_edge(0,1)
check(C, {0:2, 1:1, 2:1, 3:2, 10:1})

# In a minimum-edge failure every core deletion has positive delta_R;
# hence loss < sum(correction) <= sum_g/2. Removing all tips lowers
# radius by at most one, so minimality forces sum_g < 1.
# Therefore H < (8/9)*q. A spanning tree extending a degree-q star has
# >=q leaves, so 2*rad <= diam(T)+1 <= n-q+2 and 2*M >= q-H > 0.
print("Combined certificate: H < (8/9)*q for a putative minimum-edge failure;",
      "hence M > q/18, a contradiction.")
```
