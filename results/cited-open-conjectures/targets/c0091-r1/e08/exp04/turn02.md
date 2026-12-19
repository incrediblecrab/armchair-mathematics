```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

# B has two disjoint triangles and a unique square. Include A and C so
# identification of the order-10 obstruction does not affect the conclusion.
bases = {
    "B": [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),
          (4,6),(4,7),(5,8),(5,9),(6,8),(7,9),(8,9)],
    "H": [(0,1),(0,4),(0,5),(1,6),(1,7),(2,4),(2,6),(2,8),
          (3,5),(3,7),(3,8),(4,9),(5,10),(6,11),(7,12),(8,13),
          (9,10),(9,13),(10,11),(11,12),(12,13)],
    "A": [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,6),
          (4,7),(5,6),(5,8),(6,9),(7,8),(7,9),(8,9)],
    "C": [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),
          (4,6),(4,8),(5,7),(5,8),(6,9),(7,9),(8,9)]
}
lines = [(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)]

def expand(edges, mask):
    n = 1 + max(max(e) for e in edges)
    old = [set() for _ in range(n)]
    for u,v in edges:
        old[u].add(v)
        old[v].add(u)
    adj, ends = [], {}
    def join(u,v):
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    for u,nb in enumerate(old):
        start = len(adj)
        sub = bool(mask & (1<<u))
        adj.extend(set() for _ in range(13 if sub else 1))
        for i,v in enumerate(sorted(nb)):
            ends[u,v] = start + (i if sub else 0)
        if sub:
            for j,pts in enumerate(lines):
                for p in pts:
                    join(start+p-1, start+7+j)
    for u,v in edges:
        join(ends[u,v], ends[v,u])
    assert len(adj) == n + 12*mask.bit_count() and all(len(t)==3 for t in adj)
    reached = {0}
    stack = [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    assert len(reached) == len(adj)
    return [sorted(t) for t in adj]

def verify(adj, col):
    assert len(adj) == len(col)
    for v,nb in enumerate(adj):
        seen = {col[u] for u in nb}
        assert col[v] not in seen and len(seen)==2

def four(adj):
    x = lambda v,c: 1 + 4*v + c
    F = []
    for v,(a,b,c) in enumerate(adj):
        row = [x(v,i) for i in range(4)]
        F.append(row)
        F.extend([-p,-q] for p,q in combinations(row,2))
        for u in adj[v]:
            if u < v:
                F.extend([-x(u,i),-x(v,i)] for i in range(4))
        for i in range(4):
            F.append([-x(a,i),-x(b,i),-x(c,i)])
            for j in range(4):
                if i != j:
                    F.extend([-x(a,i),-x(b,j),-x(c,k)] for k in range(4) if k not in (i,j))
    # Fix the colours of an ordered edge by palette symmetry.
    F.extend(([x(0,0)],[x(adj[0][0],1)]))
    with Minisat22(bootstrap_with=F) as s:
        if not s.solve():
            return None
        m = set(s.get_model())
    col = [next(i for i in range(4) if x(v,i) in m) for v in range(len(adj))]
    verify(adj,col)
    return col

def unrestricted(adj):
    # Equality atoms on original edges and pairs of neighbours. Add fill
    # edges on elimination; transitivity on the resulting triangles enforces
    # equivalence consistency without enumerating all triples of the graph.
    n = len(adj)
    ids, F = {}, []
    active = {v:set() for v in range(n)}
    def atom(a,b):
        if a>b:
            a,b=b,a
        if (a,b) not in ids:
            ids[a,b] = len(ids)+1
            active[a].add(b)
            active[b].add(a)
        return ids[a,b]
    for v,nb in enumerate(adj):
        for u in nb:
            if u<v:
                F.append([-atom(u,v)])
        row = [atom(a,b) for a,b in combinations(nb,2)]
        F.append(row)
        F.extend([-a,-b] for a,b in combinations(row,2))
    while active:
        v = min(active,key=lambda i:(len(active[i]),i))
        nb = sorted(active[v])
        for a,b in combinations(nb,2):
            p,q,r = atom(v,a),atom(v,b),atom(a,b)
            F.extend(([-p,-q,r],[-p,q,-r],[p,-q,-r]))
        for u in nb:
            active[u].remove(v)
        del active[v]
    with Minisat22(bootstrap_with=F) as s:
        if not s.solve():
            return None
        m = set(s.get_model())
    # Contract only the selected majority pairs, not all true fill atoms.
    parent = list(range(n))
    def root(a):
        while parent[a]!=a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for nb in adj:
        [(a,b)] = [(a,b) for a,b in combinations(nb,2) if ids[a,b] in m]
        parent[root(b)] = root(a)
    label = {}
    col = [label.setdefault(root(v),len(label)) for v in range(n)]
    verify(adj,col)
    return col

start = monotonic()
for name,edges in bases.items():
    n = 1+max(max(e) for e in edges)
    feasible = bytearray(1<<n)
    mins, failures = [], []
    for size in range(n+1):
        stat = Counter()
        for S in combinations(range(n),size):
            mask = sum(1<<v for v in S)
            if any(feasible[mask^(1<<v)] for v in S):
                feasible[mask] = 1
                stat["pruned"] += 1
                continue
            g = expand(edges,mask)
            c = four(g)
            if c is not None:
                feasible[mask] = 1
                mins.append(mask)
                stat["minimal_four"] += 1
                continue
            failures.append(mask)
            q = unrestricted(g)
            if q is not None:
                print("HIT",name,"sites",S,"mask",mask,"order",len(g),
                      "quotient_classes",len(set(q)),"colouring",q,flush=True)
                raise SystemExit
            stat["no_loopless_quotient"] += 1
        print(name,size,dict(stat),flush=True)
    maxbad = [m for m in failures if all(feasible[m|1<<v] for v in range(n) if not m>>v&1)]
    print("DONE", name, "total_four",sum(feasible),"total_impossible",len(failures),
          "minimal_four_masks",mins,"maximal_impossible_masks",maxbad,
          "seconds",round(monotonic()-start,2),flush=True)
```
