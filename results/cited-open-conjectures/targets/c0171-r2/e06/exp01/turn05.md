```python
from math import isqrt
from collections import Counter
import networkx as nx

# Refine the previous M ceiling using a BFS tree rooted at a maximum-degree
# vertex z. Its radius is at least r=rad(G), so it contains a path P on
# exactly 2r vertices. P has at most two vertices per BFS level, at most
# three in N[z], and at most seven in levels 0 through 3.
#
# Select w=max(0,2r-7) vertices of P at levels >=4. For such a vertex v,
# let U_v be the maximum degree in its closed neighborhood. Each candidate
# for U_v has its entire closed neighborhood in three consecutive levels
# outside N[z]. At most six vertices there belong to P. The excess vertices
# are in a five-level window about v. At most ten selected vertices can
# charge any one excess vertex. There are at most e=n-D-2r+2 vertices
# outside both P and N[z], where D=Delta. Hence sum U_v <= 5w+10e.
#
# Check the path argument and its charging inequality on every connected
# atlas graph, including graphs NOT of the reduced form.
checks = 0
for G in nx.graph_atlas_g():
    if len(G) < 2 or not nx.is_connected(G):
        continue
    r = nx.radius(G)
    D = max(dict(G.degree()).values())
    for z in G:
        if G.degree(z) != D:
            continue
        T = nx.bfs_tree(G,z).to_undirected()
        u = max(nx.single_source_shortest_path_length(T,z), key=lambda v: nx.shortest_path_length(T,z,v))
        paths = nx.single_source_shortest_path(T,u)
        P = max(paths.values(),key=len)[:2*r]
        lev = nx.single_source_shortest_path_length(G,z)
        assert len(P) == 2*r and max(Counter(lev[v] for v in P).values()) <= 2
        w = max(0,2*r-7)
        selected = [v for v in P if lev[v] >= 4][:w]
        assert len(selected) == w
        e = len(G)-D-2*r+2
        total = sum(max([G.degree(v)]+[G.degree(a) for a in G[v]]) for v in selected)
        assert e >= 0 and total <= 5*w+10*e
        checks += 1
print("BFS path/window checks (graph, maximum-degree root):",checks,flush=True)

# Exact joint charge: 2R+kM = sum_v (1/d_v) sum_{u~v} f_k(d_u,d_v),
# f_k(a,b) = 2 sqrt(ab)/(a+b) + k/sqrt(ab).
# For a<=b the expression decreases in b. Thus every vertex with
# closed-neighborhood degree bound x contributes at least
# g_k(x)=min_{1<=a<=x} f_k(a,x). Use a convex decreasing minorant
# so the selected vertices need only the *sum* of their degree bounds.
LIMIT = 295               # previous universal reduced-case bound
Q = 10**8
ks = (0,1,2,3,4,5,6,7,8,9,10,12,14,16,20,24,32,48,64)
table = {}
for k in ks:
    g = [0]
    for b in range(1,LIMIT+1):
        g.append(min(isqrt((Q*(2*a*b+k*(a+b)))**2 // (a*b*(a+b)**2))
                     for a in range(1,b+1)))
    assert all(g[i]>=g[i+1] for i in range(1,LIMIT))
    hull = []
    for x in range(1,LIMIT+1):
        while len(hull)>=2:
            a,b = hull[-2:]
            if (g[b]-g[a])*(x-b) < (g[x]-g[b])*(b-a):
                break
            hull.pop()
        hull.append(x)
    seg = [None]*(LIMIT+1)
    for a,b in zip(hull,hull[1:]):
        slope,den = g[b]-g[a],b-a
        intercept = den*g[a]-slope*a
        for x in range(a,b+1):
            seg[x] = slope,intercept,den
            assert slope*x+intercept <= den*g[x]
    table[k] = g,seg

def feasible(n,d,r,A,B):
    # Assumptions of a strict violation: R<r and M<A/B.
    e=n-d-2*r+2
    if e<0 or r*r<=n-1 or n*n*B>=2*r*d*A:
        return False
    w=max(0,2*r-7)
    total=min(w*d,5*w+10*e)
    # Each selected vertex contributes at least 1/U_v to M;
    # every unselected vertex contributes at least 1/d.
    if w and B*((n-w)*total+d*w*w) >= A*d*total:
        return False
    for k in ks:
        g,seg=table[k]
        lb=(n-w)*g[d]
        if w:
            m,c,den=seg[total//w]
            lb+=(m*total+c*w)//den
        if B*lb>=Q*(2*r*B+k*A):
            return False
    return True

for label,A,B in [("short only or long root of core degree >=3",5,1),
                  ("arbitrary reduced arms",521,100)]:
    triples=[]
    for n in range(3,LIMIT+1):
        for d in range(2,n):
            rlo=max(isqrt(n-1)+1,n*n*B//(2*d*A)+1)
            for r in range(rlo,(n-d+2)//2+1):
                if feasible(n,d,r,A,B):
                    triples.append((n,d,r))
    print(label,"surviving parameter triples (not graphs):",len(triples))
    if triples:
        for i,name in enumerate(("order","maximum degree","radius")):
            hi=max(t[i] for t in triples)
            print("  largest",name,hi,"examples:",[t for t in triples if t[i]==hi][:8])
        print("  surviving orders with Delta>=16:",
              sorted({n for n,d,r in triples if d>=16}),flush=True)
```
