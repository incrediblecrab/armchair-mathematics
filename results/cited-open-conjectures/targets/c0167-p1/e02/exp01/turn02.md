```python
from functools import lru_cache
from itertools import combinations_with_replacement
import networkx as nx
import sympy as s

x = s.symbols("x")
eps = s.Rational(1, 10**14)

@lru_cache(None)
def bounds(coeff):
    roots = s.Poly.from_list(coeff, gens=x).intervals(eps=eps)
    assert sum(m for _, m in roots) == len(coeff)-1
    lo = sum(m*min(b, 0)**2 for (a,b),m in roots)
    hi = sum(m*min(a, 0)**2 for (a,b),m in roots)
    return roots[-1][0], (lo,hi)

print("Four-vertex obstruction check (use exact bipartite symmetry at equality):")
for G in nx.graph_atlas_g():
    if len(G) != 4 or not nx.is_connected(G):
        continue
    M = s.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
    P = M.charpoly(x)
    (_, _), (lo,hi) = bounds(tuple(P.all_coeffs()))
    if nx.is_bipartite(G):
        lo = hi = G.number_of_edges()
    print(sorted(dict(G.degree()).values()), s.factor(P.as_expr()), "s- >= 3:", lo >= 3)
    assert lo >= 3

for name,M in [
    ("C5", s.Matrix(nx.to_numpy_array(nx.cycle_graph(5),dtype=int).tolist())),
    ("4-matching", s.BlockMatrix([[s.ones(4)-s.eye(4),s.eye(4)],
                                  [s.eye(4),s.ones(4)-s.eye(4)]]).as_explicit())
]:
    P = M.charpoly(x)
    print(name, s.factor(P.as_expr()), s.simplify(sum(
        m*z**2 for z,m in s.roots(P.as_expr(),x).items() if z.is_negative)))

# In a sign support H containing K_k we require s-(H)<t+1<=rho(H)+1,
# rho(H)<k, and hence s-(H)<k+1. Pinching leaves s-(H-K_k)<2:
# the latter graph is isolated vertices and at most one edge.
# Project the core onto 1-perp. For independent outsiders with incidence
# matrix D, the compressed diagonal blocks are -I and 0, so the extra
# negative energy above k-1 is sum F(sigma_i^2), for sigma_i the singular
# values of (I-J/k)D. F is concave, increasing, and F(0)=0.
u = s.symbols("u", nonnegative=True)
F = lambda a: a + (s.sqrt(1+4*a)-1)/2
print("F(3-sqrt(3)) =", s.simplify(s.expand_power_base(F(3-s.sqrt(3)))))
print("Two nontrivial independent attachments for k>=3:",
      "F(2*(1-1/3)) > 2:", bool(F(s.Rational(4,3)) > 2))
# No outsider is universal to the clique, since rho(H)<k.
# Thus for k>=3 at most two outsiders touch the core, and if two do, they
# are adjacent. Every connected extension has at most k+2 vertices.
# Enumerate all such extensions, including a two-vertex pendant path.

for k in range(3,10):
    total = 0
    survivors = []
    uncertain = []
    for r in (1,2):
        for cuts in combinations_with_replacement(range(k+1), (1<<r)-1):
            cuts = (0,)+cuts+(k,)
            c = tuple(b-a for a,b in zip(cuts,cuts[1:]))
            if r==2 and c[1]>c[2]:
                continue
            d = [sum(a for i,a in enumerate(c) if i & (1<<j)) for j in range(r)]
            if max(d)==0 or max(d)==k:
                continue
            masks = [i for i,a in enumerate(c) if a]
            h = len(masks)
            Q = s.zeros(h+r)
            for i,v in enumerate(masks):
                for j,w in enumerate(masks):
                    Q[i,j] = c[w] - (1 if i==j else 0)
                for j in range(r):
                    if v & (1<<j):
                        Q[i,h+j],Q[h+j,i] = 1,c[v]
            if r==2:
                Q[h,h+1]=Q[h+1,h]=1
            total += 1
            P=Q.charpoly(x)
            (a,b),(lo,hi)=bounds(tuple(P.all_coeffs()))
            lo,hi=lo+k-h,hi+k-h
            if a>=k or lo>=k+1 or lo>=b+1:
                continue
            item=(r,c,s.factor(P.as_expr()),(float(a),float(lo)))
            if b<k and hi<a+1 and hi<k+1:
                survivors.append(item)
            else:
                uncertain.append(item)
    print("k",k,"extensions",total,"survive necessary whole-component conditions",
          survivors,"undecided",uncertain,flush=True)
```
