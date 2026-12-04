```python
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from pysat.solvers import Solver

rng = Random(260307)
trials = 32

def edges(G):
    return [(u, v) for u, row in enumerate(G) for v in sorted(row) if u < v]

def edge(u, v):
    return (min(u, v), max(u, v))

def alpha_oracle(G):
    adj = [sum(1 << v for v in row) for row in G]

    @lru_cache(None)
    def alpha(S):
        if not S:
            return 0
        T, best, pivot = S, -1, 0
        while T:
            bit = T & -T
            T ^= bit
            v = bit.bit_length() - 1
            d = (adj[v] & S).bit_count()
            if d <= 1:  # Some optimum contains this isolated vertex or leaf.
                return 1 + alpha(S & ~(bit | adj[v]))
            if d > best:
                best, pivot = d, v
        R = S ^ (1 << pivot)
        return max(alpha(R), 1 + alpha(R & ~adj[pivot]))
    return alpha

def five_cycles(G):
    out = []
    def visit(path):
        u, v = path[0], path[-1]
        if len(path) == 5:
            if u in G[v] and path[1] < v:
                out.append(tuple(path))
            return
        for w in G[v]:
            if w > u and w not in path:
                visit(path + [w])
    for u in range(len(G)):
        visit([u])
    return out

def boundary(C):
    return [edge(v, C[(i + 1) % len(C)]) for i, v in enumerate(C)]

def subdivide(G, H):
    F = [row.copy() for row in G]
    for u, v in sorted(H):
        x = len(F)
        F[u].remove(v)
        F[v].remove(u)
        F[u].add(x)
        F[v].add(x + 1)
        F.extend([{u, x + 1}, {x, v}])
    return F

def coloring52(G):
    def var(v, i):
        return 5*v + i + 1
    E = edges(G)
    with Solver(name="g3") as sat:
        for v in range(len(G)):
            for skip in range(5):  # At least two colors; extras can be trimmed.
                sat.add_clause([var(v, i) for i in range(5) if i != skip])
        for u, v in E:
            for i in range(5):
                sat.add_clause([-var(u, i), -var(v, i)])
        u, v = E[0]
        for w, pair in [(u, (0, 1)), (v, (2, 3))]:
            for i in range(5):
                sat.add_clause([var(w, i) if i in pair else -var(w, i)])
        if not sat.solve():
            return None
        pos = set(sat.get_model())
    pairs = [tuple(i for i in range(5) if var(v, i) in pos)[:2]
             for v in range(len(G))]
    assert all(len(p) == 2 for p in pairs)
    assert all(set(pairs[u]).isdisjoint(pairs[v]) for u, v in E)
    return pairs

stats = {j: [] for j in range(4, 15)}
example = first_uncolored = None
for trial in range(trials):
    G = [{(v-1) % 5, (v+1) % 5} for v in range(5)]
    faces = [(0,1,2,3,4), (0,4,3,2,1)]
    shift = rng.randrange(5)
    side = [((v-shift) % 5) % 2 for v in range(5)]
    trace = []
    for j in range(1, 15):
        n = len(G)
        full = (1 << n) - 1
        alpha = alpha_oracle(G)
        assert alpha(full) == j + 1
        choices = [(i, s) for i in range(len(faces)) for s in range(5)]
        rng.shuffle(choices)
        for i, s in choices:
            f = faces[i]
            a, b, c, d, e = f[s:] + f[:s]
            if alpha(full ^ ((1<<a) | (1<<b) | (1<<c))) == j:
                break
        else:
            raise AssertionError("no eligible facial path")
        alpha.cache_clear()
        trace.append((a, b, c))
        x, y, z = n, n+1, n+2
        faces[i:i+1] = [(a,b,z,y,x), (b,c,x,y,z), (a,x,c,d,e)]
        G.extend([set(), set(), set()])
        for u, v in [(x,y), (y,z), (x,a), (x,c), (z,b)]:
            G[u].add(v)
            G[v].add(u)
        ways = [(X,Y,Z) for X,Y,Z in product(range(2), repeat=3)
                if sum([X==Y, Y==Z, X==side[a], X==side[c], Z==side[b]]) == 1]
        side.extend(rng.choice(ways))
        if j < 4:
            continue

        E = set(edges(G))
        cycles = five_cycles(G)
        B = [frozenset(boundary(C)) for C in cycles]
        assert len(B) == len(set(B))
        face_edges = [boundary(f) for f in faces]
        assert all(frozenset(f) in set(B) for f in face_edges)
        assert Counter(p for f in face_edges for p in f) == Counter({p:2 for p in E})
        H = {p for p in E if side[p[0]] == side[p[1]]}
        assert all(H & C for C in B)
        # Exact optimum: each facial pentagon needs a hit, each edge covers
        # only two faces, and H attains that lower bound.
        t = len(H)
        assert 2*t == len(faces) == 2*(j+1)
        assert all(len(H.intersection(f)) == 1 for f in face_edges)
        F = subdivide(G, H)
        pairs = coloring52(F)
        N, A = len(F), 2+j+t
        stats[j].append((len(B), t, N, A, pairs is not None))
        if example is None or (pairs is None and first_uncolored is None):
            witness = (j, tuple(trace), sorted(H), len(B), N, A,
                       None if pairs is None else ["".join(map(str,p)) for p in pairs])
            if example is None:
                example = witness
            if pairs is None:
                first_uncolored = witness

print("j trials range_#5cycles optimal_t final_n final_alpha margin count_verified_(5:2)")
for j, rows in stats.items():
    c,t,n,a,ok = zip(*rows)
    assert len(set(t)) == len(set(n)) == len(set(a)) == 1
    print(j,len(rows),(min(c),max(c)),t[0],n[0],a[0],2*n[0]-5*a[0],sum(ok))
print("first example (j, trace, H, #5cycles, n, alpha, color pairs 0..4):", example)
print("first without a (5:2)-coloring:", first_uncolored)
```
