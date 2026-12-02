```python
from itertools import permutations, product, combinations
from collections import Counter
import base64, hashlib, zlib
from pysat.solvers import Glucose3

P = list(permutations(range(3)))  # permutation p maps sheet i to p[i]
mul = [[P.index(tuple(p[q[i]] for i in range(3))) for q in P] for p in P]
inv = [row.index(0) for row in mul]
conj = [[mul[mul[h][g]][inv[h]] for g in range(6)] for h in range(6)]
tree = [(i, i+1) for i in range(4)] + [(i, i+5) for i in range(5)]
chords = [(4,0), (5,7), (7,9), (9,6), (6,8), (8,5)]
radius = (1,1,2,3)

seen, reps = set(), []
for t in product(range(6), repeat=6):
    if t in seen:
        continue
    orbit = {tuple(row[g] for g in t) for row in conj}
    assert t == min(orbit)
    seen.update(orbit)
    group, queue = {0}, [0]
    for h in queue:
        for g in t:
            k = mul[h][g]
            if k not in group:
                group.add(k)
                queue.append(k)
    if len(group) == 6:
        assert len(orbit) == 6
        reps.append(t)
assert len(seen) == 6**6 and len(reps) == 7623
print("S3 representatives:", len(reps), flush=True)

def lift(t):
    adj = [[] for _ in range(30)]
    for (a,b), g in zip(tree + chords, (0,)*9 + t, strict=True):
        for i,j in enumerate(P[g]):
            u,v = 3*a+i, 3*b+j
            adj[u].append(v)
            adj[v].append(u)
    assert all(len(ns) == len(set(ns)) == 3 and u not in ns
               for u,ns in enumerate(adj))
    return adj

def distances(adj):
    rows = []
    for u in range(30):
        d = [-1]*30
        d[u] = 0
        queue = [u]
        for v in queue:
            for w in adj[v]:
                if d[w] == -1:
                    d[w] = d[v]+1
                    queue.append(w)
        assert len(queue) == 30
        rows.append(d)
    return rows

def cnf(rows):
    clauses = []
    for u in range(30):
        vs = list(range(4*u+1, 4*u+5))
        clauses.append(vs)
        clauses.extend([-a,-b] for a,b in combinations(vs,2))
    for u in range(30):
        for v in range(u+1,30):
            d = rows[u][v]
            for c,r in enumerate(radius):
                if d <= r:
                    clauses.append([-(4*u+c+1), -(4*v+c+1)])
    return clauses

def verify_witness(adj, rows, model):
    positive = {l for l in model if l > 0}
    colours = []
    for u in range(30):
        c, = [c for c in range(4) if 4*u+c+1 in positive]
        colours.append(c)
    for u,c in enumerate(colours):
        assert all(rows[u][v] > radius[c] for v in range(u)
                   if colours[v] == c)
        # Recheck on the lift without using the distance matrix or the CNF.
        ball = {u}
        for _ in range(radius[c]):
            ball |= {w for v in ball for w in adj[v]}
        assert all(v == u or colours[v] != c for v in ball)
    return colours

def check_unsat(t, original):
    import networkx as nx
    G = nx.Graph()
    G.add_edges_from((3*a+i,3*b+i) for a,b in tree for i in range(3))
    for (a,b),g in zip(chords,t):
        G.add_edges_from((3*a+i,3*b+P[g][i]) for i in range(3))
    regen = cnf(dict(nx.all_pairs_shortest_path_length(G)))
    assert regen == original
    with Glucose3(bootstrap_with=regen, with_proof=True) as s:
        assert s.solve() is False
        proof = s.get_proof()

    # Unit-propagation checker independent of the solver. Retaining deleted
    # clauses is sound because every accepted addition is already entailed.
    db = [tuple(cl) for cl in regen]
    additions = []
    def rup(cl):
        true = {-x for x in cl}
        if any(-x in true for x in true):
            return True
        while True:
            n = len(true)
            for old in db:
                if any(x in true for x in old):
                    continue
                left = [x for x in old if -x not in true]
                if not left:
                    return True
                if len(left) == 1:
                    true.add(left[0])
            if len(true) == n:
                return False
    for line in proof:
        if line.startswith("d "):
            continue
        *cl, end = map(int,line.split())
        assert end == 0 and rup(cl), ("non-RUP addition", line)
        db.append(tuple(cl))
        additions.append(line)
        if not cl:
            break
    assert additions and db[-1] == ()
    raw = ("\n".join(additions)+"\n").encode()
    print("verified RUP additions:", len(additions), "sha256:", hashlib.sha256(raw).hexdigest())
    print("RUP refutation (zlib+base64):", base64.b64encode(zlib.compress(raw,9)).decode())

diameters = Counter()
digest = hashlib.sha256()
for index,t in enumerate(reps,1):
    adj = lift(t)
    rows = distances(adj)
    clauses = cnf(rows)
    with Glucose3(bootstrap_with=clauses) as solver:
        sat = solver.solve()
        model = solver.get_model() if sat else None
    if sat is False:
        print("UNSAT candidate:", index, t, [P[g] for g in t], flush=True)
        check_unsat(t, clauses)
        break
    assert sat is True
    colours = verify_witness(adj, rows, model)
    diameters[max(map(max,rows))] += 1
    digest.update(bytes(t) + bytes(colours))
    if index == 1:
        print("example chord permutations:", [P[g] for g in t],
              "witness in vertex order 3*v+i:", "".join("ABCD"[c] for c in colours),
              flush=True)
    if index % 2000 == 0:
        print("verified:", index, flush=True)
else:
    assert sum(diameters.values()) == 7623
    print("SAT and directly verified:", sum(diameters.values()), "UNSAT: 0")
    print("representatives by lift diameter:", sorted(diameters.items()))
    print("sha256 of concatenated (6 permutation indices, 30 colour indices) byte records:",
          digest.hexdigest())
```
