```python
from collections import Counter, deque
from itertools import combinations, permutations
from pysat.solvers import Minisat22

# Try to certify all 8! wirings at once. On the rim put A at 0,4,8,12,
# colour every odd vertex 0, and colour the remaining even vertices 1.
rim = [2 if v % 4 == 0 else 1 if v % 2 == 0 else 0 for v in range(16)]
orders = ["02413", "03124", "02314", "01234", "01234", "01234"]
mult = {(0,4):2, (1,3):2, (1,5):2, (2,4):2, (0,5):3, (2,3):3, (1,4):1}
cuts = [(0,4), (1,3), (1,5), (2,4)]
inc = [[] for _ in range(6)]
for (i,j), m in mult.items():
    for k in range(m):
        inc[i].append((j,k))
        inc[j].append((i,k))
for row in inc:
    row.sort()
def port(i,j,k):
    return 5*i + inc[i].index((j,k))

pent = [[5*i + int(c) for c in order] for i,order in enumerate(orders)]
edges = [(q[t],q[(t+1)%5]) for q in pent for t in range(5)]
edges += [(port(i,j,k), port(j,i,k)) for (i,j),m in mult.items()
          for k in range(m) if k or (i,j) not in cuts]
ports = [p for i,j in cuts for p in (port(i,j,0),port(j,i,0))]
P = set(ports)
adj = [[] for _ in range(30)]
for u,v in edges:
    adj[u].append(v)
    adj[v].append(u)
assert [v for v in range(30) if len(adj[v]) == 2] == sorted(ports)
assert all(len(adj[v]) == 3 for v in range(30) if v not in P)

dist = []
for s in range(30):
    d = [99]*30
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if d[v] == 99:
                d[v] = d[u]+1
                q.append(v)
    assert max(d) < 99
    dist.append(d)

# For the fixed rim colouring, a sufficient wiring-independent condition is
# that all expansion ports are 1 or B. Force a selected port to B in 2-SAT.
# An auxiliary vertex x forces all *unselected* ports into the 1 side of
# the bipartition. Never use x in packing-distance calculations.
x = 30
aug = [row[:] for row in adj] + [ports[:]]
for v in ports:
    aug[v].append(x)

def residual(T):
    side, parent = {}, {}
    for s in [x, *range(30)]:
        if s in T or s in side:
            continue
        side[s], parent[s] = 0, -1
        q = deque([s])
        while q:
            u = q.popleft()
            for v in aug[u]:
                if v in T:
                    continue
                if v not in side:
                    side[v], parent[v] = 1-side[u], u
                    q.append(v)
                elif side[v] == side[u]:
                    a, b = [u], [v]
                    while parent[a[-1]] != -1:
                        a.append(parent[a[-1]])
                    while b[-1] not in a:
                        b.append(parent[b[-1]])
                    cycle = a[:a.index(b[-1])+1] + b[-2::-1] if len(b)>1 else a[:a.index(v)+1]
                    assert len(cycle)%2 and len(set(cycle)) == len(cycle)
                    assert all(cycle[(i+1)%len(cycle)] in aug[w] for i,w in enumerate(cycle))
                    return cycle, None
    return None, side

def search(limit):
    seen, stats = set(), Counter()
    def visit(T):
        if T in seen:
            return None
        seen.add(T)
        stats["nodes"] += 1
        clauses = [[v+1] for v in T & P]
        for u,v in combinations(sorted(T),2):
            if dist[u][v] <= 2:
                clauses.append([u+1,v+1])
            if dist[u][v] <= 3:
                clauses.append([-u-1,-v-1])
        with Minisat22(bootstrap_with=clauses) as s:
            if not s.solve():
                stats["2sat_prunes"] += 1
                return None
            B = {lit-1 for lit in s.get_model() if lit > 0}
        cycle = next((q for q in pent if T.isdisjoint(q)), None)
        if cycle is None:
            cycle, side = residual(T)
            if cycle is None:
                return [3 if v in T and v in B else 2 if v in T else side[v] for v in range(30)]
        if len(T) < limit:
            for v in cycle:
                if v != x:
                    ans = visit(T | {v})
                    if ans is not None:
                        return ans
        return None
    ans = visit(frozenset())
    print("uniform-template hit limit", limit, dict(stats), "found", ans is not None, flush=True)
    return ans

exp = search(6)
if exp is None:
    exp = search(30)  # Failure at the ten-hit lower bound is not a rejection.
if exp is not None:
    C = rim + exp
    print("rim:", "".join(map(str,rim)), "expansion:", " ".join(
        "".join(map(str,exp[i:i+5])) for i in range(0,30,5)))
    print("ordered expansion ends in full graph:", [16+p for p in ports])
    print("colour counts:", [C.count(k) for k in range(4)], flush=True)
    # Independent intact-graph verification, including paths crossing twice.
    fixed = [(i,(i+1)%16) for i in range(16)] + [(i,i+2) for i in range(0,16,4)]
    fixed += [(16+u,16+v) for u,v in edges]
    base = [0]*46
    for u,v in fixed:
        base[u] |= 1<<v
        base[v] |= 1<<u
    classes = [sum(1<<v for v,c in enumerate(C) if c==k) for k in range(4)]
    checked = 0
    for perm in permutations(ports):
        g = base[:]
        for u,p in zip(range(1,16,2),perm):
            v = 16+p
            g[u] |= 1<<v
            g[v] |= 1<<u
        assert all(m.bit_count()==3 for m in g)
        for u,c in enumerate(C):
            ball = 1<<u
            front = ball
            for _ in range((1,1,2,3)[c]):
                near = 0
                while front:
                    b = front & -front
                    front ^= b
                    near |= g[b.bit_length()-1]
                front = near & ~ball
                ball |= front
            assert ball & classes[c] == 1<<u, (perm,u,c)
        checked += 1
    print("intact graphs certified by the identical labelled colouring:", checked)
else:
    print("Only the uniform-template restriction failed; no wiring has been rejected.")
```
