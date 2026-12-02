```python
from itertools import permutations, product, combinations
from collections import defaultdict, Counter, deque
from functools import lru_cache
import base64, zlib
import numpy as np
from pysat.solvers import Minisat22, Glucose3

cycles = [(0,) + p for p in permutations(range(1, 5)) if p[0] < p[-1]]
rank = {p: i for i, p in enumerate(cycles)}
powers = [12**i for i in range(6)]
N = 12**6
radii = (1, 1, 2, 3)

@lru_cache(None)
def local_action(perm):
    result = []
    for c in cycles:
        t = tuple(perm[i] for i in c)
        k = t.index(0)
        t = t[k:] + t[:k]
        result.append(rank[min(t, (0,) + t[:0:-1])])
    return np.array(result, dtype=np.int32)

def quotient(name):
    if name == "K6":
        edges = list(combinations(range(6), 2))
        sigmas = list(permutations(range(6)))
    else:
        edges = [(i, 3+j) for i in range(3) for j in range(3)
                 for _ in range(3 if i == j else 1)]
        sigmas = [tuple(p[i % 3] + 3*((i//3) ^ swap) for i in range(6))
                  for p in permutations(range(3)) for swap in range(2)]
    inc = [[e for e, uv in enumerate(edges) if v in uv] for v in range(6)]
    assert len(edges) == 15 and all(len(row) == 5 for row in inc)
    return edges, inc, sigmas

def action_table(edges, inc, sigmas):
    bundles = defaultdict(list)
    for e, uv in enumerate(edges):
        bundles[uv].append(e)
    src = list(bundles.values())
    rows = []
    for s in sigmas:
        targets = [bundles[tuple(sorted((s[u], s[v])))] for u, v in bundles]
        for images in product(*(permutations(dst) for dst in targets)):
            emap = [None]*15
            for source, target in zip(src, images):
                for a, b in zip(source, target):
                    emap[a] = b
            row = []
            for v, w in enumerate(s):
                perm = tuple(inc[w].index(emap[e]) for e in inc[v])
                row.append(powers[w] * local_action(perm))
            rows.append(row)
    return np.ascontiguousarray(np.array(rows).transpose(1, 0, 2))

def expansion(edges, inc, digits):
    links = [(5*u + inc[u].index(e), 5*v + inc[v].index(e))
             for e, (u, v) in enumerate(edges)]
    for v, digit in enumerate(digits):
        c = cycles[digit]
        links.extend((5*v+c[i], 5*v+c[(i+1) % 5]) for i in range(5))
    adj = [[] for _ in range(30)]
    for u, v in links:
        assert u != v and v not in adj[u]
        adj[u].append(v)
        adj[v].append(u)
    assert len(links) == 45 and all(len(a) == 3 for a in adj)
    return links, adj

def var(v, c):
    return 4*v + c + 1

vertex_clauses = []
for v in range(30):
    xs = [var(v, c) for c in range(4)]
    vertex_clauses.append(xs)
    vertex_clauses.extend([-a, -b] for a, b in combinations(xs, 2))

def formula(adj):
    clauses = vertex_clauses.copy()
    diameter = 0
    for u in range(30):
        dist = [-1]*30
        dist[u] = 0
        q = deque([u])
        while q:
            v = q.popleft()
            for w in adj[v]:
                if dist[w] == -1:
                    dist[w] = dist[v]+1
                    q.append(w)
        assert min(dist) == 0
        diameter = max(diameter, max(dist))
        for w in range(u+1, 30):
            for c, r in enumerate(radii):
                if dist[w] <= r:
                    clauses.append([-var(u, c), -var(w, c)])
    return clauses, diameter

def check_model(model, adj):
    positive = {x for x in model if x > 0}
    colours = []
    for u in range(30):
        (c,) = [c for c in range(4) if var(u, c) in positive]
        colours.append(c)
    # Check on the graph, independently of the CNF and its distance table.
    for u, c in enumerate(colours):
        ball = {u}
        for _ in range(radii[c]):
            ball |= {w for v in ball for w in adj[v]}
        assert all(colours[w] != c for w in ball if w != u)
    return ''.join("ABCD"[c] for c in colours)

def masks(clause):
    p = n = 0
    for x in clause:
        if x > 0:
            p |= 1 << (x-1)
        else:
            n |= 1 << (-x-1)
    return p, n

def unit_conflict(db, t, f):
    if t & f:
        return True
    while True:
        before = t | f
        for p, n in db:
            if (p & n) or (p & t) or (n & f):
                continue
            a, b = p & ~f, n & ~t
            free = a | b
            if not free:
                return True
            if not (free & (free-1)):
                t |= a
                f |= b
        if before == (t | f):
            return False

def certify_unsat(clauses):
    with Glucose3(bootstrap_with=clauses, with_proof=True) as g:
        assert not g.solve()
        proof = g.get_proof()
    db = [masks(c) for c in clauses]
    kept = []
    for line in proof:
        if not line.strip() or line.startswith("d"):
            continue
        xs = list(map(int, line.split()))
        assert xs[-1] == 0
        p, n = masks(xs[:-1])
        assert unit_conflict(db, n, p), ("non-RUP addition", line)
        db.append((p, n))
        kept.append(line)
        if not (p | n):
            break
    assert kept and kept[-1].strip() == "0"
    encoded = base64.b64encode(zlib.compress('\n'.join(kept).encode(), 9)).decode()
    print("Independently checked RUP additions:", len(kept),
          "proof (base64 of zlib-compressed DIMACS additions):", encoded, flush=True)

def run(name):
    edges, inc, sigmas = quotient(name)
    table = action_table(edges, inc, sigmas)
    group = table.shape[1]
    assert group == (720 if name == "K6" else 2592)
    seen = np.zeros(N, dtype=bool)
    orbits, labelled, sizes = Counter(), Counter(), Counter()
    samples = set()
    for k in range(N):
        if seen[k]:
            continue
        digits = tuple((k//p) % 12 for p in powers)
        orbit = np.unique(sum(table[v, :, d] for v, d in enumerate(digits)))
        weight = len(orbit)
        assert int(orbit[0]) == k and group % weight == 0 and not seen[orbit].any()
        seen[orbit] = True
        sizes[weight] += 1
        links, adj = expansion(edges, inc, digits)
        clauses, diameter = formula(adj)
        with Minisat22(bootstrap_with=clauses) as solver:
            without_D = solver.solve(assumptions=[-var(v, 3) for v in range(30)])
            sat = without_D or solver.solve()
            if sat:
                witness = check_model(solver.get_model(), adj)
                assert ("D" not in witness) == without_D
        outcome = "D-free SAT" if without_D else "SAT requiring D" if sat else "UNSAT"
        orbits[diameter, outcome] += 1
        labelled[diameter, outcome] += weight
        if outcome not in samples:
            samples.add(outcome)
            print(name, outcome, "digits", digits, "diameter", diameter,
                  "orbit size", weight, flush=True)
            if sat:
                print("witness in incidence order:", witness, flush=True)
            else:
                print("quotient edges indexed from 0:", edges,
                      "cycle orders as edge IDs:",
                      [[inc[v][i] for i in cycles[d]] for v, d in enumerate(digits)],
                      "expanded edges:", links, flush=True)
                certify_unsat(clauses)
    assert seen.all() and sum(labelled.values()) == N
    print(name, "group", group, "representatives", sum(orbits.values()),
          "labelled", sum(labelled.values()), "orbit-size histogram", sorted(sizes.items()),
          flush=True)
    for key in sorted(orbits):
        print("diameter/outcome", key, "orbits", orbits[key], "labelled", labelled[key])
    print("DONE", name, flush=True)

run("K6")
run("matched K3,3")
```
