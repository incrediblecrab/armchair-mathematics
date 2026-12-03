```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def edge(u, v):
    return tuple(sorted((u, v)))

A = nx.cycle_graph(11)
for i in (1, 2):
    for x in (-i, 1-i):
        A.add_edge(x % 11, (x + 3*i + 1) % 11)
rim = [edge(i, (i+1) % 5) for i in range(5)]
inner = sorted({edge(*e) for e in A.edges} - set(rim))
E = rim + inner
H = set()
def walk(p):
    if len(p) == 5:
        if A.has_edge(p[-1], p[0]):
            H.add(sum(1 << E.index(edge(p[i], p[(i+1)%5])) for i in range(5)))
        return
    for v in A[p[-1]]:
        if v > p[0] and v not in p:
            walk(p + [v])
for v in A:
    walk([v])
assert len(H) == 8

col = [sum(1 << i for i in s) for s in combinations(range(5), 2)]
per = [[col.index(sum(1 << p[i] for i in range(5) if a >> i & 1))
        for a in col] for p in permutations(range(5))]
oid, reps = {}, []
for t in product(range(10), repeat=3):
    if t not in oid:
        j = len(reps)
        reps.append(t)
        for p in per:
            oid[tuple(p[a] for a in t)] = j
D = [sum(1 << j for j,b in enumerate(col) if not a & b) for a in col]
T = [1023 ^ (1 << a) for a in range(10)]
@lru_cache(None)
def ext(s):
    adj = [[] for _ in A]
    for j,(u,v) in enumerate(inner):
        L = T if s >> j & 1 else D
        adj[u].append((v,L))
        adj[v].append((u,L))
    def solve(dom, todo):
        if not todo:
            return True
        u = min(todo, key=lambda x: dom[x].bit_count())
        rest = todo - {u}
        opts = dom[u]
        while opts:
            b = opts & -opts
            opts ^= b
            a = b.bit_length()-1
            q = dom.copy()
            for v,L in adj[u]:
                if v in rest:
                    q[v] &= L[a]
                    if not q[v]:
                        break
            else:
                if solve(q,rest):
                    return True
        return False
    ans = 0
    for j,t in enumerate(reps):
        d = [1023]*11
        for u,a in zip((0,3,4),t):
            for v,L in adj[u]:
                d[v] &= L[a]
        if solve(d,set(range(5,11))):
            ans |= 1 << j
    return ans
safe = {}
for r in range(1,32):
    unmet = [c >> 5 for c in H if not c & r]
    local = [s for s in range(1024) if all(s & c for c in unmet)
             and all(any(s & c == 1 << j for c in unmet)
                     for j in range(10) if s >> j & 1)]
    safe[r] = (1 << len(reps))-1
    for s in local:
        safe[r] &= ext(s)

G = nx.dodecahedral_graph()
faces = [(0,1,2,3,19), (0,1,8,9,10), (0,10,11,18,19)]
def boundary(f):
    return [edge(f[i],f[(i+1)%5]) for i in range(5)]
B = sorted(set.union(*(set(boundary(f)) for f in faces)))
assert len(B) == 12
actions = [[B.index(edge(p[u],p[v])) for u,v in B]
           for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter() if p[0]==0]
assert len(actions) == 6
def images(m):
    return {sum(1 << a[i] for i in range(12) if m >> i & 1) for a in actions}
def x(v,a):
    return 1+10*v+a
S = Solver(name='g4')
def clause(*c):
    S.add_clause(list(c))
for v in G:
    clause(*(x(v,a) for a in range(10)))
    for a,b in combinations(range(10),2):
        clause(-x(v,a),-x(v,b))
clause(x(0,0))
for u,v in G.edges:
    e = edge(u,v)
    for a,b in product(range(10), repeat=2):
        if col[a] & col[b]:
            soft = (201+B.index(e),) if a != b and e in B else ()
            clause(-x(u,a),-x(v,b),*soft)

# A single coloring is asked to work even if all outside edges stay direct,
# and for every orientation and local repair of each inserted disk.
nextvar = 213
tests = []
for f in faces:
    for a,d in product(range(5),(1,-1)):
        z = [f[(a+d*i)%5] for i in range(5)]
        u,v,w = z[0],z[3],z[4]
        flags = list(range(nextvar,nextvar+len(reps)))
        nextvar += len(flags)
        for (i,j,k),h in oid.items():
            clause(-x(u,i),-x(v,j),-x(w,k),flags[h])
        tests.append(([B.index(e) for e in boundary(z)],flags))
stats, badstats = Counter(), Counter()
bad, done = [], set()
for m in range(4096):
    if m in done:
        continue
    orbit = images(m)
    done.update(orbit)
    rs = [sum(((m >> b) & 1) << i for i,b in enumerate(row)) for row,_ in tests]
    if 0 in rs:
        continue
    key = tuple(sorted(rs[j].bit_count() for j in (0,10,20)))
    ass = [-201-i for i in range(12) if not m >> i & 1]
    for r,(_,flags) in zip(rs,tests):
        ass.extend(-v for j,v in enumerate(flags) if not safe[r] >> j & 1)
    stats[key] += len(orbit)
    if S.solve(assumptions=ass):
        pos = set(S.get_model())
        z = [next(a for a in range(10) if x(v,a) in pos) for v in range(20)]
        for u,v in G.edges:
            assert z[u] != z[v]
            if edge(u,v) not in B or not m >> B.index(edge(u,v)) & 1:
                assert not col[z[u]] & col[z[v]]
        for r,(row,_) in zip(rs,tests):
            vs = [next(iter(set(B[row[i-1]]) & set(B[row[i]]))) for i in range(5)]
            assert safe[r] >> oid[z[vs[0]],z[vs[3]],z[vs[4]]] & 1
    else:
        bad.append(m)
        badstats[key] += len(orbit)
print("B in bit order:", B)
print("rim masks covered / total:", sum(stats.values())-sum(badstats.values()), "/", sum(stats.values()))
print("failed orbit representatives:", len(bad), "first 40:", bad[:40])
print("failures by sorted rim repair counts:", sorted(badstats.items()))
S.delete()
```
