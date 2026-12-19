```python
from itertools import combinations, permutations
from collections import Counter, defaultdict

# Interpret r=4 as four a's and four b's per copy. Enumerate a superset
# of permutation switches, so no choice of the routing permutations is lost.
# Each port sends one arc to an a and receives one from a b in each copy.
# If q arcs go from b to a, the a's have 12-3-q internal arcs in total.
# Their outdegrees >=4 therefore require >=7+q heavy a->b arcs.
# Mader's forest bound on their eight endpoints is 7. Thus q=0, the
# heavy graph is a tree, and every complementary degree pair is (3,4)/(4,3).
I = range(4)
K = tuple((u, v) for u in I for v in I if u != v)
perms = list(permutations(I))
def canon(missing):
    return min(tuple(sorted((p[u], p[v]) for u, v in missing)) for p in perms)

patterns = sorted({canon(c) for c in combinations(K, 3)})
trees = defaultdict(list)
for h in combinations([(u, v) for u in I for v in I], 7):
    adj = [[] for _ in range(8)]
    for u, v in h:
        adj[u].append(v+4)
        adj[v+4].append(u)
    seen = {0}
    queue = [0]
    for u in queue:
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    if len(seen) == 8:
        d = tuple(map(len, adj))
        trees[d[:4], d[4:]].append(h)
assert sum(map(len, trees.values())) == 4096

def module(data):
    ma, mb, pa, pb, h = data
    # Ports 0..2; local vertices a_i=3+i and b_i=7+i.
    return ([(3+u, 3+v) for u, v in K if (u,v) not in ma] +
            [(7+u, 7+v) for u, v in K if (u,v) not in mb] +
            [(3+u, 7+v) for u, v in h] +
            [(p, 3+pa[p]) for p in range(3)] +
            [(7+pb[p], p) for p in range(3)])

def vertex(v, block):
    return v if v < 3 else v + 8*block

def network(arcs, multiplicities):
    n = 3 + 8*len(multiplicities)
    adj = [[] for _ in range(2*n)]
    cap, dest, first = [], [], {}
    def edge(u, v, c):
        j = len(cap)
        adj[u].append((v, j))
        adj[v].append((u, j+1))
        cap.extend((c, 0))
        dest.extend((v, u))
        return j
    for v in range(n):
        edge(2*v, 2*v+1, 1 if v<3 else multiplicities[(v-3)//8])
    for block, count in enumerate(multiplicities):
        for u, v in arcs:
            j = edge(2*vertex(u,block)+1, 2*vertex(v,block), count)
            if block == 0:
                first[u,v] = j
    def flow(u, v, deleted=False):
        s, t = 2*u+1, 2*v
        residual = cap.copy()
        if deleted:
            residual[first[u,v]] = 0
        for f in range(3):
            par = [-1]*len(adj)
            par[s] = -2
            queue = [s]
            for x in queue:
                for y, e in adj[x]:
                    if residual[e] and par[y] == -1:
                        par[y] = e
                        if y == t:
                            break
                        queue.append(y)
                if par[t] != -1:
                    break
            if par[t] == -1:
                return f
            y = t
            while y != s:
                e = par[y]
                residual[e] -= 1
                residual[e^1] += 1
                y = dest[e^1]
        return 3
    return flow

def intact(arcs, m):
    # All ordered pair types: ports, the first marked copy, or two
    # different marked copies. Returned flow 3 means at least 3.
    same = network(arcs, (1, m-1))
    cross = network(arcs, (1, 1, m-2))
    for u in range(11):
        for v in range(11):
            if u != v and (f := same(u,v)) < 3:
                return (u,v,f)
    for u in range(3,11):
        for v in range(11,19):
            if (f := cross(u,v)) < 3:
                return (u,v,f)
    return None

def ordinary_certificate(arcs, m):
    n = 3+8*m
    E = {(vertex(u,b), vertex(v,b)) for b in range(m) for u,v in arcs}
    assert len(E) == 31*m and all(u != v for u,v in E)
    out = [set() for _ in range(n)]
    inc = [set() for _ in range(n)]
    for u,v in E:
        out[u].add(v)
        inc[v].add(u)
    def reach(adj, s, S, skip=None):
        seen = {s}
        q = [s]
        for x in q:
            for y in adj[x]:
                if y not in S and y not in seen and (x,y) != skip:
                    seen.add(y)
                    q.append(y)
        return seen
    subsets = [frozenset(c) for j in range(3) for c in combinations(range(n),j)]
    for S in subsets:
        s = next(v for v in range(n) if v not in S)
        assert len(reach(out,s,S)) == len(reach(inc,s,S)) == n-len(S)
    heavy_cuts = {}
    for u,v in sorted(E):
        if len(out[u]) == 3:
            S = out[u]-{v}
        elif len(inc[v]) == 3:
            S = inc[v]-{u}
        else:
            S = next(S for S in subsets if u not in S and v not in S
                     and v not in reach(out,u,S,(u,v)))
            if 3 <= u < 11:
                heavy_cuts[u,v] = tuple(sorted(S))
        assert len(S) == 2 and v not in reach(out,u,S,(u,v))
    return n,len(E),len(subsets),dict(Counter((len(inc[v]),len(out[v])) for v in range(n))),heavy_cuts

hist = {m:Counter() for m in (4,5)}
retained = Counter()
ncase = 0
first = {}
best = {}
for ma in patterns:
    pa = tuple(sorted(v for u,v in ma))
    rows = tuple(1+sum(x == u for x,y in ma) for u in I)
    for mb in patterns:
        cols = tuple(1+sum(y == v for x,y in mb) for v in I)
        for pb in sorted(set(permutations(x for x,y in mb))):
            for h in trees[rows,cols]:
                data = (ma,mb,pa,pb,h)
                arcs = module(data)
                ncase += 1
                for m in (4,5):
                    flow = network(arcs, (1,m-1))
                    # After deletion each tail has just three outgoing arcs:
                    # these capped values are the exact endpoint flows.
                    vals = tuple(flow(3+u,7+v,True) for u,v in h)
                    hist[m][(sum(f<2 for f in vals),vals.count(2),vals.count(3))] += 1
                    if min(vals) >= 2 and (m not in best or vals.count(2) > best[m][0]):
                        best[m] = (vals.count(2),data,vals,intact(arcs,m))
                    if vals == (2,)*7 and intact(arcs,m) is None:
                        retained[m] += 1
                        if m not in first:
                            first[m] = (data,ordinary_certificate(arcs,m))
print("canonical missing-arc patterns per side:",len(patterns))
print("routing representatives (residual isomorphisms allowed):",ncase)
for m in (4,5):
    print("m =",m,"histogram (#flows<2, #flows=2, #flows=3):",sorted(hist[m].items()))
    print("passing all tests:",retained[m],"best:",best.get(m))
    if m in first:
        print("COUNTEREXAMPLE AND ORDINARY CERTIFICATE:",first[m])
```
