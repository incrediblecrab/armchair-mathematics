```python
from itertools import product

# Look for a sector that satisfies BOTH its junctions without help from
# the preceding/following sector. Normalize the junction colors to 0,1.
def valid_path(w):
    return w[0] == 0 and w[-1] == 1 and all(a != b for a,b in zip(w,w[2:]))

def compatible(u,v):
    return (valid_path(u) and valid_path(v)
            and u[1] != v[1] and u[-2] != v[-2]
            and len(set(u) | set(v)) == 3
            and (len(u) == 2 or len(set(u)) == 3))

paths = {k: [(0,)+s+(1,) for s in product(range(3),repeat=k-1)
             if valid_path((0,)+s+(1,))] for k in range(1,6)}
print("Compatible sector counts, rows p=1..5, columns q=1..5:")
for p in paths:
    print([sum(compatible(u,v) for u in paths[p] for v in paths[q])
           for q in paths])

# Small explicit witness library. Use both main words for unlike types;
# for like types use the inner main and the outer alternate.
types = {1:"S", 2:"T", 3:"T", 4:"U", 5:"U"}
main = {1:"01", 2:"021", 3:"0221", 4:"00211", 5:"002211"}
alt = {2:"001", 3:"0011", 4:"01201", 5:"012201"}
def rep(k):
    return k if k == 1 else 2+(k-2)%4

def word(k, alternate):
    w = tuple(map(int,(alt if alternate else main)[rep(k)]))
    while len(w) < k+1:
        # Keep endpoints, their first/last neighbors, and the exact palette.
        a,b = w[:2]
        d = next(x for x in w if x != a)
        e = next(x for x in w if x != b)
        w = (a,b,d,e)+w
    return w

def sector(p,q):
    u = word(p,False)
    v = word(q,types[rep(p)] == types[rep(q)])
    assert len(u) == p+1 and len(v) == q+1 and compatible(u,v)
    return u,v

for p,q in product(range(1,42),repeat=2):
    if (p,q) != (1,1):
        sector(p,q)
print("Explicit sector library verified for all 1680 ordered pairs 1<=p,q<=41 except (1,1).")

# Independently build ordinary adjacency sets, assign the template
# coloring, and check the paper's predicate, including two-sector rings.
def check(n,p,q):
    adj, color = [], []
    def vertex(c):
        adj.append(set())
        color.append(c)
        return len(color)-1
    def edge(a,b):
        assert a != b
        adj[a].add(b)
        adj[b].add(a)
    c = vertex(3)
    x = [vertex(i%2 if i < n-1 or n == 2 else 2) for i in range(n)]
    u,v = sector(p,q)
    for i in range(n):
        a,b = x[i],x[(i+1)%n]
        palette = (color[a],color[b],3-color[a]-color[b])
        assert set(palette) == {0,1,2}
        h = vertex(3)
        for inner,w in [(True,u),(False,v)]:
            path = [a]+[vertex(palette[t]) for t in w[1:-1]]+[b]
            for z in path:
                edge(z,h)
                if inner:
                    edge(z,c)
            for s,t in zip(path,path[1:]):
                edge(s,t)
    assert all(len({color[z] for z in ns}) >= min(len(ns),3) for ns in adj)
    return len(adj)

total = nv = 0
for n,p,q in product(range(2,13),range(1,14),range(1,14)):
    if (p,q) != (1,1):
        nv += check(n,p,q)
        total += 1
print("Direct graph checks: rings =",total,"vertex neighborhoods =",nv,"violations = 0")
```
