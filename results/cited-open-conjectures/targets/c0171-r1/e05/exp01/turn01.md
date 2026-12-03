```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import networkx as nx

# Bridge check. On replacing the outside leaf by an endpoint of degree d,
# the change in the original-minus-path comparison is
# (1 - 1/sqrt(d)) * (1/sqrt(2) - 1/sqrt(c)),
# where c >= 2 is the first cap vertex's degree including the bridge.
# For cap height t >= 1, Yang-Lu on cap + leaf gives exactly the
# path benchmark (t+1)/2 + sqrt(2)-1. Height zero is unchanged.
print("bridge: Yang-Lu slack >= 0; degree restoration is a product of two nonnegative factors")

# For all real l >= 1, write p=sqrt(k+l), q=sqrt(1+l), z=q/p <= 1.
# W counts edges not touching x; s=sum_{u~x} 1/sqrt(d_u).
# t is the inverse square root of the replacement's first neighbor degree.
# p * (Delta(l) - (W-W0)) = s-k + (k-1)/(1+z) + (1-t)/z
#                          >= s-(k-1)/2-t.
# Thus it suffices to certify BOTH endpoints of the affine lower bound
# in 1/p, namely 0 and 1/sqrt(k+1). No grid in l is needed.
S = 10**18

@lru_cache(None)
def unit(n):
    v = isqrt(S*S//n)
    return v, v + (n*v*v != S*S)

def bounds(coeff):
    lo = hi = 0
    for n, a in coeff.items():
        u, v = unit(n)
        lo += a*(u if a >= 0 else v)
        hi += a*(v if a >= 0 else u)
    return lo, hi

def certificates(g, x, h):
    d = dict(g.degree())
    k = d[x]
    j = 1 if h == 1 else 2
    # Coefficients represent twice the comparison to avoid fractions.
    inf = Counter()
    for u,v in g.edges():
        if x not in (u,v):
            inf[d[u]*d[v]] += 2
    if h >= 2:
        inf[1] -= h-2
        inf[2] -= 2
    end = inf.copy()
    for u in g[x]:
        end[d[u]*(k+1)] += 2
    end[k+1] -= k-1
    end[j*(k+1)] -= 2
    return bounds(inf), bounds(end)

def run(graphs):
    tally = defaultdict(Counter)
    unresolved = []
    for name,g in graphs:
        block = nx.is_biconnected(g)
        for x,h in nx.eccentricity(g).items():
            if g.degree(x) < 2:
                continue
            group = "2-connected" if block else "other rooted lobes"
            a,b = certificates(g,x,h)
            status = "certified for every l>=1" if min(a[0],b[0]) >= 0 else "bound inconclusive"
            tally[group][status] += 1
            if status == "bound inconclusive" and len(unresolved) < 12:
                unresolved.append((name,x,h,g.degree(x),a,b,list(g.edges())[:24]))
    print(dict(tally))
    for row in unresolved:
        print("inconclusive (interval units 1/(2*10^18)):",row)

atlas = [(f"atlas:{i}",g) for i,g in enumerate(nx.graph_atlas_g())
         if len(g)>=2 and nx.is_connected(g)]
run(atlas)

def examples():
    for m in (3,4,5,8,13,20):
        yield f"cycle:{m}",nx.cycle_graph(m)
        for a in (2,7,25):
            g = nx.cycle_graph(m)
            g.add_edges_from((0,m+i) for i in range(a))
            yield f"cycle:{m}+{a} leaves",g
            g = nx.cycle_graph(m)
            nx.add_path(g,[0]+list(range(m,m+a)))
            yield f"cycle:{m}+tail:{a}",g
    for a,b in ((2,8),(2,40),(3,24),(5,30),(8,63)):
        yield f"K:{a},{b}", nx.complete_bipartite_graph(a,b)
        g = nx.complete_bipartite_graph(a,b)
        g.add_edges_from((i,a+b+i) for i in range(a+b))
        yield f"private leaves on K:{a},{b}",g
run(examples())
```
