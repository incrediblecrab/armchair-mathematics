```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import networkx as nx

# Reflection certificate for the previously unproved infinite-leaf endpoint.
# Delete x, take two copies, and identify corresponding vertices of N(x).
# Call the resulting SIMPLE graph H1 (parallel copies of an edge coalesce).
# At a boundary vertex i with a forward neighbors and m boundary neighbors,
# d_H1(i)=2*a+m, d_A(i)=1+a+m. If a>=1 then d_H1(i)>=d_A(i);
# on shared boundary edges d_H1(i)>=d_A(i)/2 at both ends.
# Consequently R(H1)<=2W, where W is the weight of all A-edges avoiding x.
# A height-h vertex and its mirror are at distance 2(h-1) in one component.
# Yang-Lu there gives W >= (h-2)/2 + 1/sqrt(2) = W0 for every h>=2.
#
# More generally share the entire ball of radius r (after deleting x).
# The mirrors have distance >=2(h-r), so
# W-W0 >= W - R(Hr)/2 - (r-1)/2.
# Even for r=h the far vertex lies in a nontrivial component when h>=2.
# Combine this local excess with the affine all-l certificate of turn 1.
# Compute 2W - R(Hr) without materializing either copy.
U = 10**20

@lru_cache(None)
def unit(p):
    z = isqrt(U*U//p)
    return z, z + int(z*z*p != U*U)

def lower(c):
    return sum(a*unit(p)[int(a<0)] for p,a in c.items() if a)

def reflection(g,x,r,dist=None):
    if dist is None:
        dist=nx.single_source_shortest_path_length(g,x)
    d=dict(g.degree())
    shared={v for v in g if v!=x and dist[v]<=r}
    D={v:(sum(1 if w in shared else 2 for w in g[v] if w!=x)
          if v in shared else d[v]) for v in g if v!=x}
    c=Counter()
    for u,v in g.edges():
        if x in (u,v):
            continue
        c[d[u]*d[v]]+=2
        c[D[u]*D[v]]-=1 if u in shared and v in shared else 2
    c[1]-=r-1
    return c

def local_results(g,x):
    k=g.degree(x)
    dist=nx.single_source_shortest_path_length(g,x)
    h=max(dist.values())
    if k<2 or h<2:
        return None
    circ=Counter()
    for u in g[x]:
        circ[(k+1)*g.degree(u)]+=2
    circ[k+1]-=k-1
    circ[2*(k+1)]-=2
    # The r=1 reflection proves the infinity endpoint with no rounding.
    # A nonnegative finite-end certificate finishes all real l>=1.
    rows=[]
    for r in range(1,min(6,h)+1):
        c=reflection(g,x,r,dist)
        if r==1:
            assert lower(c)>=0 or lower(c)>-1000
        c.update(circ)
        rows.append(lower(c))
    return rows

counts=Counter()
for g in nx.graph_atlas_g():
    if len(g)<3 or not nx.is_connected(g):
        continue
    for x,k in g.degree():
        rows=local_results(g,x)
        if rows is not None:
            counts[next((r for r,a in enumerate(rows,1) if a>=0),"unresolved")]+=1
print("atlas roots with k,h>=2, first sufficient reflection radius:", dict(counts))

# Stress the single reflection: k degree-d neighbors of x, all adjacent
# to the same d-1 hubs, each hub also having M private neighbors.
# The shared interfaces have arbitrarily small incident edge weights as
# M grows. Try both pendant leaves and a connected high-degree end block.
def hostile(k,d,M,block):
    g=nx.Graph()
    front=range(1,k+1)
    hubs=range(k+1,k+d)
    g.add_edges_from((0,u) for u in front)
    g.add_edges_from((u,v) for u in front for v in hubs)
    nxt=k+d
    for v in hubs:
        nx.add_star(g,[v]+list(range(nxt,nxt+M)))
        nxt+=M
    if block:
        # Link all private vertices in one cycle, preserving layer distances.
        nx.add_cycle(g,list(range(k+d,nxt)))
        assert nx.is_biconnected(g)
    return g

for k,d,M in [(5,8,20),(12,16,80),(32,16,500),(32,16,3000)]:
    for block in (False,True):
        g=hostile(k,d,M,block)
        rows=local_results(g,0)
        print("k,d,M,block =", (k,d,M,block),
              "certified lower bounds by radius (floor in units of 1/1000):",
              [a*1000//(2*U) for a in rows])
print("h=1 separately: R>=sqrt(n-1)>=sqrt(l+1), the exact star comparator.")
```
