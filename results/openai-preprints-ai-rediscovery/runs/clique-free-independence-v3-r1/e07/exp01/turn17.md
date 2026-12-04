```python
from fractions import Fraction as F
from math import lcm
import networkx as nx

# All edges now lie in linearly many triangles. A component at scale s is
# the independent s-blowup of a Cartesian product. Of h bundles, j are
# single K_{10,10,10} factors; each other bundle is ten K_3 factors.
def profile(v,H):
    u = int(v)
    z = v-u
    w = z*(1-z)
    scales = [(s,p) for s,p in [(u,1-z),(u+1,z)] if p]
    m3 = sum(p*s**3 for s,p in scales)
    q = -2+(400-H)*v/200+802*w/v
    g = (93*v+3+2*q-6000*m3/(H*v*v))/(120*v)
    rows = []
    for s,weight in scales:
        for h,share in [(21,g),(19,1-g)]:
            # Mix j=1 and j=15 at fixed s,h.
            jmean = (2*H*share*v*v/(s*s)-10*h)/90
            assert 1 < jmean < 15
            p = (jmean-1)/14
            for j,frac in [(15,p),(1,1-p)]:
                D = 20*h*s
                t = (10*h+90*j)*s*s
                # sum of squared edge codegrees per vertex (edges counted once).
                k2 = (10*h+990*j)*s**3
                assert k2 == 11*s*t-100*h*s**3
                rows.append((weight*frac/2,D,t,k2))
    E = lambda f: sum(p*f(D,t,k2) for p,D,t,k2 in rows)
    d, tbar = E(lambda D,t,k:D), E(lambda D,t,k:t)
    assert (d,tbar)==(400*v,H*v*v)
    A,B,C = d+1, 2*E(lambda D,t,k:D*D-t)/d, 3*E(lambda D,t,k:D*t-k)/tbar
    assert (B-2*A,2*B-A-C)==(q,0)
    assert -2-5*v/2 <= q <= -v
    return q,g,4*tbar/(3*d*d)

for v in [F(20),F(41,2),F(2099,100),F(99991,17)]:
    for H in map(F,[700,800,900]):
        print("v,H,q,high triangle share,R:", v,H,*profile(v,H))

# Check the connectivity surgery on small analogues with unequal blowup
# scales. The last Cartesian factor specifies the K_3 axis to rewire.
from itertools import product,combinations
def component(a,s):
    base = nx.cartesian_product(nx.complete_multipartite_graph(a,a,a),nx.complete_graph(3))
    X = nx.Graph()
    for v,w in base.edges:
        X.add_edges_from(((v,i),(w,j)) for i,j in product(range(s),repeat=2))
    return X,((0,0),0),[((0,l),i) for l,i in product([1,2],range(s))]

def stats(G):
    c = [len(G[u].keys() & G[v].keys()) for u,v in G.edges]
    t = nx.triangles(G)
    assert all(not G.has_edge(a,b) for u,v in G.edges for a,b in
               combinations(G[u].keys() & G[v].keys(),2))
    return (len(G),len(c),sum(t.values())//3,sorted(c),
            sum(d*d for _,d in G.degree), sum(G.degree[x]*t[x] for x in G))

for reps in [1,2,4]:
    pieces = [(a,s) for a,s in [(2,2),(3,2),(2,3),(3,3)] for _ in range(reps)]
    G = nx.Graph()
    stars = []
    for i,(a,s) in enumerate(pieces):
        X,x,Y = component(a,s)
        G.add_edges_from(((i,u),(i,v)) for u,v in X.edges)
        stars.append(((i,x),[(i,y) for y in Y]))
    before = stats(G)
    for x,Y in stars:
        G.remove_edges_from((x,y) for y in Y)
    for i,(x,Y) in enumerate(stars):
        G.add_edges_from((stars[i-1][0],y) for y in Y)
    after = stats(G)
    assert nx.is_connected(G) and before[:4]==after[:4]
    print("connected splice: copies, n, min codegree, changes to sum d² and sum d*t:",
          reps,len(G),min(after[3]),after[4]-before[4],after[5]-before[5])
```
