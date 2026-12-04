```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

def require(test, *witness):
    if not test:
        raise AssertionError(witness)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def union(rows, m):
    u = 0
    for i in bits(m):
        u |= rows[i]
    return u

def components(g, m):
    out = []
    while m:
        c = m & -m
        while True:
            d = c | (union(g, c) & m)
            if d == c:
                break
            c = d
        out.append(c)
        m ^= c
    return out

def is_path6(g):
    return (len(g) == 6 and
            sorted(m.bit_count() for m in g) == [1, 1, 2, 2, 2, 2] and
            len(components(g, 63)) == 1)

# Boundary audit without a size bound. z is a neighbor (or a pass) from a
# vertex of J. V and X are its closed-neighborhood bits at v and x.
# For a component of an induced subgraph, any adjacent vertex in the
# defining set belongs to that same component.
boundary = Counter()
for V, X, H, J in product(range(2), repeat=4):
    if H != (not V) or J != (H and not X):
        continue
    boundary[V, X, H, J] += 1
    if not J and not X:
        require(V, "uncovered exit does not see v")
        # z cannot equal v: no vertex of J is adjacent or equal to v.
        # Hence z itself is a neighbor of v nonadjacent to x touching J.
    if not (V and not X) and not X:
        require(J, "unsafe regroup", V, X, H, J)
print("admissible one-step boundary rows (N[v],N[x],H,J):", sorted(boundary))

# Check the two local induced-subgraph implications independently on all
# 2^15 labeled six-vertex graphs. Exterior edges never change an induced
# subgraph on these six names.
pairs = tuple(combinations(range(6), 2))
local = Counter()
for mask in range(1 << len(pairs)):
    g = [0] * 6
    for j in bits(mask):
        a,b = pairs[j]
        g[a] |= 1 << b
        g[b] |= 1 << a
    def edge(a,b):
        return bool(g[a] & (1 << b))

    # Order x,v,y,q,a,b. A partial touch of connected K gives an actual
    # edge ab in K separating the neighbors and nonneighbors of q.
    if (edge(0,1) and edge(1,2) and not edge(0,2) and
        all(not edge(i,j) for i in (0,1) for j in (3,4,5)) and
        edge(2,3) and not edge(2,4) and not edge(2,5) and
        edge(3,4) and not edge(3,5) and edge(4,5)):
        require(is_path6(g), "partial touch without P6", mask)
        local["partial touch: P6"] += 1

    # Order x,v,y,q,r,p. Require only the original memberships, qr,
    # and safety/mobility of p after (v,x,y)->(y,v,q). Do NOT assume
    # that p sees x or that p belongs to a particular component.
    if (edge(0,1) and edge(1,2) and not edge(0,2) and
        all(not edge(i,j) for i in (0,1) for j in (3,4)) and
        edge(2,3) and not edge(2,4) and edge(3,4) and edge(4,5) and
        all(not edge(i,5) for i in (1,2,3))):
        if is_path6(g):
            local["relay reply: P6"] += 1
        else:
            cycle = (5,0,1,2,3,4)
            require(all(g[a] == (1 << cycle[i-1] | 1 << cycle[(i+1)%6])
                        for i,a in enumerate(cycle)), "wrong cycle", mask)
            require(cycle[1:4] == (0,1,2) and cycle[5] == 4,
                    "cycle placement is not the pre-relay state")
            local["relay reply: induced C6 at original placement"] += 1
print("unbounded local obstruction counts:", dict(local))
require(len(local) == 3 and set(local.values()) == {1}, local)

# Independent end-to-end guard/relay audit on each connected P6-free
# graph in the atlas. Check every x, y, component, q, and robber reply.
stats = Counter()
for graph in nx.graph_atlas_g():
    n = len(graph)
    if not n or not nx.is_connected(graph):
        continue
    g = tuple(sum(1 << j for j in graph[i]) for i in range(n))
    if any(is_path6(tuple(sum(((g[i] >> k) & 1) << j for j,k in enumerate(s))
                          for i in s)) for s in combinations(range(n),6)):
        continue
    stats["connected P6-free atlas graphs"] += 1
    full = (1 << n) - 1
    cl = tuple(m | 1 << i for i,m in enumerate(g))
    for v in range(n):
        for H in components(g, full & ~cl[v]):
            xs = [x for x in bits(g[v]) if g[x] & H]
            require(xs, "no gateway", g,v,H)
            for x in xs:
                Js = components(g, H & ~cl[x])
                for s in bits(H):
                    replies = cl[s] & ~(cl[v] | cl[x])
                    require(not replies & ~(H & ~cl[x]), "first reply escaped", g,v,x,H,s)
                for J in Js:
                    require(J.bit_count() < H.bit_count(), "no descent", g,v,x,H,J)
                    ys = [y for y in bits(g[v] & ~cl[x]) if g[y] & J]
                    if not ys:
                        stats["regroup branches"] += 1
                        require(J in components(g, full & ~cl[x]), "not global component", g,v,x,J)
                        for s in bits(J):
                            require(not cl[s] & ~cl[x] & ~J, "regroup leaked", g,v,x,J,s)
                        continue
                    for y in ys:
                        for s in bits(J):
                            require(not cl[s] & ~(cl[v] | cl[x] | cl[y]) & ~J,
                                    "second reply escaped", g,v,x,y,J,s)
                        for K in components(g, J & ~cl[y]):
                            qs = [q for q in bits(J & g[y]) if g[q] & K]
                            require(qs, "no boundary q", g,v,x,y,J,K)
                            for q in qs:
                                require(K & ~g[q] == 0, "q not complete", g,v,x,y,K,q)
                                for r in bits(K):
                                    ps = cl[r] & ~(cl[y] | cl[v] | cl[q])
                                    if not ps:
                                        stats["relay positions with no safe reply"] += 1
                                    else:
                                        stats["relay positions with a safe reply"] += 1
                                    for p in bits(ps):
                                        cycle = (p,x,v,y,q,r)
                                        S = sum(1 << a for a in set(cycle))
                                        require(len(set(cycle)) == 6 and all(
                                            g[a] & S == (1 << cycle[i-1] | 1 << cycle[(i+1)%6])
                                            for i,a in enumerate(cycle)),
                                            "pre-relay placement not on induced C6", g,cycle)
                                        stats["individual C6 reply certificates"] += 1
print("atlas guard-transfer/relay census:", dict(stats))
```
