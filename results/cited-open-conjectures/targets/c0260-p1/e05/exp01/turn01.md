```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Glucose4

start = monotonic()

def edge(u, v):
    return (u, v) if u < v else (v, u)

def mark_orbit(t, perms, seen):
    seen.add(t)
    todo = [t]
    while todo:
        a = todo.pop()
        for perm in perms:
            b = tuple(sorted(perm[i] for i in a))
            if b not in seen:
                seen.add(b)
                todo.append(b)

def partitions(n, lo=2):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest

def matchings(V, index):
    if not V:
        yield ()
        return
    for j in range(1, len(V)):
        for rest in matchings(V[1:j] + V[j+1:], index):
            yield (index[V[0], V[j]],) + rest

def same_weight(a, b):
    return a["w"] == b["w"]

def kernels(n):
    # Suppression leaves a bridgeless loopless cubic multigraph. By Petersen,
    # it is a union of a perfect matching and cycles (including digons).
    pairs = list(combinations(range(n), 2))
    index = {e:i for i, e in enumerate(pairs)}
    reps = defaultdict(list)
    for part in partitions(n):
        cycles, base, permgens = [], Counter(), []
        for k in part:
            a = sum(map(len, cycles))
            C = list(range(a, a+k))
            for j in range(k):
                base[edge(C[j], C[(j+1) % k])] += 1
            maps = [list(range(n)) for _ in range(2)]
            for j in range(k):
                maps[0][C[j]] = C[(j+1) % k]
                maps[1][C[j]] = C[-j % k]
            permgens.extend(maps)
            if cycles and len(cycles[-1]) == k:
                p = list(range(n))
                for u, v in zip(cycles[-1], C):
                    p[u], p[v] = v, u
                permgens.append(p)
            cycles.append(C)
        perms = set(tuple(index[edge(p[u], p[v])] for u, v in pairs)
                    for p in permgens)
        perms.discard(tuple(range(len(pairs))))
        seen = set()
        for M in matchings(tuple(range(n)), index):
            if M in seen:
                continue
            mark_orbit(M, perms, seen)
            counts = base.copy()
            counts.update(pairs[i] for i in M)
            K = nx.Graph()
            K.add_nodes_from(range(n))
            K.add_weighted_edges_from(((u,v,w) for (u,v),w in counts.items()),
                                      weight="w")
            if not nx.is_connected(K) or any(K[u][v]["w"] == 1 for u,v in nx.bridges(K)):
                continue
            key = (tuple(sorted(counts.values())), sum(nx.triangles(K).values()))
            if not any(GraphMatcher(K, H, edge_match=same_weight).is_isomorphic()
                       for H in reps[key]):
                reps[key].append(K)
    return [K for bucket in reps.values() for K in bucket]

def subdivisions(K):
    b = len(K)
    bundles = {}
    E = []
    for u,v in sorted(edge(u,v) for u,v in K.edges):
        k = K[u][v]["w"]
        bundles[u,v] = list(range(len(E), len(E)+k))
        E.extend([(u,v)]*k)
    m = len(E)
    perms = set()
    for f in GraphMatcher(K, K, edge_match=same_weight).isomorphisms_iter():
        p = list(range(m))
        for (u,v), ids in bundles.items():
            dest = bundles[edge(f[u], f[v])]
            for i,j in zip(ids, dest):
                p[i] = j
        perms.add(tuple(p))
    for ids in bundles.values():
        for i,j in zip(ids, ids[1:]):
            p = list(range(m))
            p[i], p[j] = j, i
            perms.add(tuple(p))
    perms.discard(tuple(range(m)))
    parallel = [ids for ids in bundles.values() if len(ids) > 1]
    for k in range(1, min(4, 12-b)+1):
        seen = set()
        for t in combinations_with_replacement(range(m), k):
            if t in seen or any(sum(i not in t for i in ids) > 1 for ids in parallel):
                continue
            mark_orbit(t, perms, seen)
            fresh = b
            F = []
            for i,(u,v) in enumerate(E):
                for _ in range(t.count(i)):
                    F.append(edge(u, fresh))
                    u = fresh
                    fresh += 1
                F.append(edge(u,v))
            assert fresh == b+k and len(F) == len(set(F))
            yield (fresh, tuple(sorted(F)), tuple(range(b, fresh)))

# Each entry is (core order, internal edges, socket vertices).
cores = [(1, (), (0,0,0))]
for n in (3,4):
    cores.append((n, tuple(sorted(edge(i,(i+1)%n) for i in range(n))), tuple(range(n))))
for n in range(2, 11, 2):
    Ks = kernels(n)
    before = len(cores)
    for K in Ks:
        cores.extend(subdivisions(K))
    print("kernel order, kernel types, simple subdivided core types:",
          n, len(Ks), len(cores)-before, flush=True)
print("core counts (order,sockets), including singleton hub:",
      sorted(Counter((n,len(P)) for n,E,P in cores).items()), flush=True)

class Local:
    def __init__(self, n, E, P, proof=False):
        self.E = tuple(E) + tuple((u,n+i) for i,u in enumerate(P))
        self.base = len(E)
        m = len(self.E)
        inc = [[] for _ in range(n+len(P))]
        self.masks = []
        for i,(u,v) in enumerate(self.E):
            assert u != v
            inc[u].append(i)
            inc[v].append(i)
            self.masks.append((1<<u) | (1<<v))
        adjacent = [(set(inc[u]) | set(inc[v])) - {i}
                    for i,(u,v) in enumerate(self.E)]
        F = []
        self.weak = [6*m+i+1 for i in range(m)]
        self.cap = [7*m+i+1 for i in range(len(P))]
        for i in range(m):
            xs = [self.x(i,c) for c in range(6)]
            F.append(xs)
            F.extend([-a,-b] for a,b in combinations(xs,2))
            if P:
                w = self.weak[i]
                F.extend([[-xs[0],w], [-xs[1],w], [-w,xs[0],xs[1]]])
            near = adjacent[i].union(*(adjacent[j] for j in adjacent[i]))
            for j in near:
                if j < i:
                    for c in range(0 if j in adjacent[i] else 2, 6):
                        F.append([-xs[c], -self.x(j,c)])
        self.others = []
        for i,u in enumerate(P):
            s = self.base+i
            a,b = [e for e in inc[u] if e != s]
            self.others.append((a,b))
            # When this socket's bridge is strong, enforce at most one
            # other incident strong color if cap[i] is assumed.
            F.append([-self.cap[i], self.weak[s], self.weak[a], self.weak[b]])
        self.s = Glucose4(bootstrap_with=F, with_proof=proof)

    @staticmethod
    def x(i,c):
        return 6*i+c+1

    def solve(self, A):
        if not self.s.solve(assumptions=A):
            return None
        model = self.s.get_model()
        C = tuple(next(c for c in range(6) if model[6*i+c] > 0)
                  for i in range(len(self.E)))
        # Independently check both kinds of classes using endpoint sets
        # and the full local graph, not the SAT conflict clauses.
        U = [0]*6
        for mask,c in zip(self.masks,C):
            assert not (mask & U[c])
            U[c] |= mask
        for mask,c in zip(self.masks,C):
            for d in range(2,6):
                assert c == d or (mask & U[d]) != mask
        return C

    def profile(self, r, children, words=False):
        A = []
        assignments = list(zip((i for i in range(len(self.cap)) if i != r), children))
        for i,(ordinary,k) in assignments:
            w = self.weak[self.base+i]
            if not ordinary:
                A.append(-w)
            if k == 3:              # 3 represents infeasible, not a minimum
                A.append(w)
            elif k == 2:
                A.append(self.cap[i])
        s = self.base+r
        a,b = self.others[r]
        def checked(extra):
            C = self.solve(A+extra)
            if C is not None:
                for i,(ordinary,k) in assignments:
                    z = C[self.base+i]
                    if z < 2:
                        assert ordinary
                    else:
                        assert k < 3 and k + sum(C[j]>=2 for j in self.others[i]) <= 3
            return C
        ordinary = checked([self.x(s,0)])
        strong = None
        for k,extra in enumerate(([self.x(a,0), self.x(b,1)], [self.cap[r]], [])):
            strong = checked([self.x(s,2)] + extra)
            if strong is not None:
                assert sum(strong[j]>=2 for j in (a,b)) == k
                break
        else:
            k = 3
        state = (ordinary is not None,k)
        if words:
            indices = sorted(range(len(self.E)), key=lambda j:edge(*self.E[j]))
            word = lambda C: None if C is None else "".join(str(C[j]) for j in indices)
            return state, word(ordinary), word(strong)
        return state

# Bellman relaxation counts vertices excluding the temporary pendant.
# Children of minimum 0 and 1 impose exactly the same local restriction:
# there are at most two other strong colors on the parent side.
best = {}
cache = [{} for _ in cores]
sweep = 0
while True:
    sweep += 1
    old = best.copy()
    freq = Counter()
    for ci,(n,E,P) in enumerate(cores):
        p = len(P)
        solver = None
        for kids in product(old, repeat=p-1):
            effective = tuple((o,max(1,k)) for o,k in kids)
            subtrees = tuple(old[z] for z in kids)
            cost = n + sum(t[0] for t in subtrees)
            for r in range(p):
                key = (r,effective)
                if key not in cache[ci]:
                    if solver is None:
                        solver = Local(n,E,P)
                    cache[ci][key] = solver.profile(r,effective)
                z = cache[ci][key]
                freq[p,z] += 1
                if z not in best or cost < best[z][0]:
                    best[z] = (cost,ci,r,subtrees)
        if solver is not None:
            solver.s.delete()
    print("sweep, smallest orders by (ordinary, strong minimum; 3=infeasible):",
          sweep, {z:t[0] for z,t in sorted(best.items())},
          "seconds", round(monotonic()-start,1), flush=True)
    if {z:t[0] for z,t in best.items()} == {z:t[0] for z,t in old.items()}:
        break
print("fixed-point transition counts by (number of sockets, output state);",
      "all socket choices counted, including symmetric ones:", sorted(freq.items()))

def expand(tree):
    order = 0
    F = []
    def visit(t):
        nonlocal order
        _,ci,r,kids = t
        n,E,P = cores[ci]
        offset = order
        order += n
        F.extend((offset+u,offset+v) for u,v in E)
        for i,kid in zip((i for i in range(len(P)) if i != r),kids):
            F.append((offset+P[i],visit(kid)))
        return offset+P[r]
    root = visit(tree)
    assert order == tree[0]
    return order,tuple(sorted(edge(u,v) for u,v in F)),root

for z,t in sorted(best.items()):
    n,E,r = expand(t)
    L = Local(n,E,(r,))
    got,ordinary,strong = L.profile(0,(),True)
    assert got == z
    L.s.delete()
    print("smallest witness:", z, "order", n, "root", r, "internal edges", E,
          "lex words including pendant to vertex", n, "ordinary/min-strong:", ordinary,strong)

bad = []
for a,b in combinations_with_replacement(sorted(best),2):
    ordinary = a[0] and b[0]
    strong = a[1] < 3 and b[1] < 3 and a[1]+b[1] <= 3
    print("join", a,b, "ordinary", ordinary, "strong", strong)
    if not ordinary and not strong:
        bad.append((a,b))
print("incompatible unordered pairs:",len(bad))
if bad:
    a,b = min(bad,key=lambda ab:sum(best[z][0] for z in ab))
    n,E,r = expand(best[a])
    m,F,s = expand(best[b])
    G = tuple(sorted(E + tuple((u+n,v+n) for u,v in F) + ((r,n+s),)))
    print("candidate order", n+m, "full edges", G, flush=True)
    L = Local(n+m,G,(),proof=True)
    assert L.solve([]) is None
    proof = L.s.get_proof()
    print("unrestricted UNSAT; DRUP lines:",len(proof),"last:",proof[-1])
    if len(proof) <= 2000:
        print("\n".join(proof))
    L.s.delete()
```
