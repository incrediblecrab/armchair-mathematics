```python
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Solver

radii = (1, 1, 2, 3)
profiles = [p for p in product(*(range(r + 1) for r in radii)) if p.count(0) == 1]
N = len(profiles)
def compatible(p, q):
    return all(a + 1 + b > r for a, b, r in zip(p, q, radii))

def distances(G):
    return dict(nx.all_pairs_shortest_path_length(G))

def valid(w, d):
    return all(w[u] != w[v] or d[u][v] > radii[int(w[u])]
               for u, v in combinations(range(len(w)), 2))

def clauses(G, d):
    def x(v, c): return 1 + 4*v + c
    out = []
    for v in G:
        out.append([x(v, c) for c in range(4)])
        out.extend([-x(v, a), -x(v, b)] for a, b in combinations(range(4), 2))
    for u, v in combinations(G, 2):
        out.extend([-x(u, c), -x(v, c)] for c, r in enumerate(radii) if d[u][v] <= r)
    return out

# A transfer state is the right profile of the PRECEDING block.
# arc[i,j] stores a block colouring compatible with i and having right profile j.
def transfer(G, left, right):
    d = distances(G)
    assert d[left][right] >= 2
    cnf = clauses(G, d)
    def switch(t, i): return 1 + 4*len(G) + N*t + i
    for t, port in enumerate((left, right)):
        for i, p in enumerate(profiles):
            s = switch(t, i)
            for c, (a, r) in enumerate(zip(p, radii)):
                cnf.extend([-s, -(1 + 4*v + c)] for v in G if d[port][v] < a)
                if a < r:
                    cnf.append([-s] + [1 + 4*v + c for v in G if d[port][v] == a])
    pairs = {}
    with Solver(name='g3', bootstrap_with=cnf) as sat:
        for i, j in product(range(N), repeat=2):
            if sat.solve(assumptions=[switch(0, i), switch(1, j)]):
                pos = set(sat.get_model())
                w = ''.join(str(next(c for c in range(4) if 1+4*v+c in pos))
                            for v in range(len(G)))
                assert valid(w, d)
                for port, idx in ((left, i), (right, j)):
                    actual = tuple(min([r] + [d[port][v] for v in G if int(w[v]) == c])
                                   for c, r in enumerate(radii))
                    assert actual == profiles[idx]
                pairs[i, j] = w
    arcs = {}
    for (i, j), w in pairs.items():
        for h, p in enumerate(profiles):
            if compatible(p, profiles[i]):
                arcs.setdefault((h, j), w)
    matrix = tuple(sum(1 << j for j in range(N) if (i, j) in arcs) for i in range(N))
    return matrix, arcs, len(pairs), d[left][right]

def mul(A, B):
    rows = []
    for row in A:
        z = 0
        for j in range(N):
            if (row >> j) & 1:
                z |= B[j]
        rows.append(z)
    return tuple(rows)

def diag(M):
    return sum((row >> i) & 1 for i, row in enumerate(M))

def original(P, e, f, n):
    G = nx.Graph()
    G.add_nodes_from(range(10*n))
    for i in range(n):
        for a, b in P.edges():
            if {a, b} not in (set(e), set(f)):
                G.add_edge(10*i+a, 10*i+b)
        G.add_edge(10*i+e[0], 10*((i+1) % n)+e[1])
        j = 1-i if i < 2 else i
        G.add_edge(10*i+f[0], 10*j+f[1])
    assert nx.is_connected(G) and all(v == 3 for _, v in G.degree())
    return G

def walk(arcs, start, end):
    paths = {start: ()}
    for A in arcs:
        nxt = {}
        for (i, j), w in A.items():
            if i in paths and j not in nxt:
                nxt[j] = paths[i] + (w,)
        paths = nxt
    return paths.get(end)

def test(name, P, e, f):
    L = P.copy()
    L.remove_edge(*e)
    Q = L.copy()
    Q.remove_edge(*f)
    D = nx.disjoint_union(Q, Q) if list(Q.nodes()) == list(range(10)) else None
    assert D is not None
    D.add_edges_from([(e[0], 10+e[1]), (f[0], 10+f[1]), (10+f[0], f[1])])
    T, A, lcount, dl = transfer(L, e[1], e[0])
    U, B, dcount, dd = transfer(D, e[1], 10+e[0])
    print(name, "L,D terminal distances", (dl, dd), "joint profile counts", (lcount, dcount),
          "transfer sizes", (len(A), len(B)), "D contains Petersen-e generator",
          all((t & ~u) == 0 for t, u in zip(T, U)), flush=True)
    power, k, seen = T, 1, {}
    while power not in seen:
        seen[power] = k
        M = mul(U, power)
        print("n", k+2, "diagonal(L^k,D L^k)", (diag(power), diag(M)),
              "entries(D L^k)", sum(row.bit_count() for row in M))
        if not diag(M):
            G = original(P, e, f, k+2)
            with Solver(name='g3', bootstrap_with=clauses(G, distances(G))) as sat:
                print("intact graph SAT:", sat.solve(), "edges:", sorted(G.edges()))
        power, k = mul(power, T), k+1
    print("first power repetition: L^%d = L^%d" % (k, seen[power]))
    # Seek short constructive certificates: a seed and an insertable two-sheet word.
    opts = {}
    for q in range(N):
        extra = walk([A, A], q, q)
        if extra:
            opts[q] = (extra, {n: walk([B]+[A]*(n-2), q, q) for n in (3, 4)})
    for n in (3, 4):
        qs = [q for q, (_, seeds) in opts.items() if seeds[n]]
        if not qs:
            print("no two-sheet insertion witness for seed", n)
            continue
        q = max(qs, key=lambda h: sum(bool(w) for w in opts[h][1].values()))
        extra, seeds = opts[q]
        seed = seeds[n]
        for j in (0, 1, 2):
            w = ''.join(seed + j*extra)
            assert valid(w, distances(original(P, e, f, n+2*j)))
        print("seed n", n, "boundary", profiles[q], "sheet words",
              [''.join(seed)[i:i+10] for i in range(0, 10*n, 10)], "append pair", extra)

labels = list(combinations(range(1, 6), 2))
K = nx.Graph()
K.add_nodes_from(range(10))
K.add_edges_from((u, v) for u, v in combinations(range(10), 2)
                 if set(labels[u]).isdisjoint(labels[v]))
test("KG", K, (0, 7), (1, 5))

P = nx.Graph()
P.add_nodes_from(range(10))
for i in range(5):
    P.add_edges_from([(i, (i+1)%5), (5+i, 5+(i+2)%5), (i, 5+i)])
test("spokes", P, (0, 5), (1, 6))
```
