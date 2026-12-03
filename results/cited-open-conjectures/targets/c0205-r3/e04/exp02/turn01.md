```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Minisat22

n = 15
V = range(n)
ALL = (1 << n) - 1
faces = [(0, 2, 4), (0, 3, 5), (1, 2, 5)]
edges = set()

def octahedron(parts):
    for P, Q in combinations(parts, 2):
        for x in P:
            for y in Q:
                edges.add(tuple(sorted((x, y))))

octahedron([(0, 1), (2, 3), (4, 5)])
for i, face in enumerate(faces):
    octahedron([(x, 6 + 3*i + j) for j, x in enumerate(face)])

arcs = sorted((x, y) for a, b in edges for x, y in [(a, b), (b, a)])
m = len(arcs)
assert len(edges) == 39 and m == 78
out = [[j+1 for j, (x, y) in enumerate(arcs) if x == v] for v in V]
inc = [[j+1 for j, (x, y) in enumerate(arcs) if y == v] for v in V]
nb = [sum(1 << arcs[j-1][1] for j in out[v]) for v in V]
assert all(len(out[v]) == 4 for v in range(6, 15))
deletions = [sum(1 << v for v in s) for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 121

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def crossing(U, W):
    return sum(1 << j for j, (x, y) in enumerate(arcs)
               if (U >> x) & 1 and (W >> y) & 1)

# In a heavy-arc witness, removing the sole crossing e leaves both
# semidegrees >=3 everywhere. Therefore even the full host with the
# entire crossing removed must have both semidegrees >=3. This filter
# is necessary, not a sufficient test for the completed digraph.
# A smaller witness can be padded to two deletions without deleting x,y.
masks = np.arange(1 << n, dtype=np.int32)
pc = np.array([v.bit_count() for v in range(1 << n)], dtype=np.uint8)
tail = np.array([1 << x for x, y in arcs], dtype=np.int32)[:, None]
head = np.array([1 << y for x, y in arcs], dtype=np.int32)[:, None]
cut_masks = set()
valid_partitions = 0
for S in deletions:
    if S.bit_count() != 2:
        continue
    U = masks[(masks & S) == 0]
    W = (ALL ^ S) ^ U
    good = (U != 0) & (W != 0)
    for v in indices(ALL ^ S):
        opposite = np.where((U & (1 << v)) != 0, W, U)
        good &= pc[opposite & nb[v]] <= len(out[v]) - 3
    U, W = U[good], W[good]
    valid_partitions += len(U)
    hits = ((U & tail) != 0) & ((W & head) != 0)
    for row in np.packbits(hits.T, axis=1, bitorder="little"):
        cut_masks.add(int.from_bytes(row.tobytes(), "little"))

# For selected e in F, F is a sole-crossing witness iff F\{e} is absent.
# A superset of an already available absence requirement adds no option.
options = [[] for _ in arcs]
for F in sorted(cut_masks, key=lambda a: (a.bit_count(), a)):
    for j in indices(F):
        T = F ^ (1 << j)
        if not any((old & T) == old for old in options[j]):
            options[j].append(T)
print("host edges/arcs/deletions:", len(edges), m, len(deletions))
print("heavy-witness filter: ordered partitions, distinct crossings, "
      "nondominated options across all arcs:",
      valid_partitions, len(cut_masks), sum(map(len, options)), flush=True)

solver = Minisat22()
next_id = m
def fresh():
    global next_id
    next_id += 1
    return next_id

def clause(lits):
    solver.add_clause(list(lits))

highout, highin = [], []
for v in V:
    if v >= 6:
        for i, j in combinations(out[v] + inc[v], 2):
            clause([i, j])  # at most one absent private incident direction
    for side, flags in [(out[v], highout), (inc[v], highin)]:
        d = len(side)
        if v < 6:
            for group in combinations(side, d-2):
                clause(group)  # degree >=3
        h = fresh()
        flags.append(h)
        for group in combinations(side, d-3):
            clause([-h, *group])
        for group in combinations(side, 4):
            clause([h] + [-a for a in group])
    clause([highout[v], highin[v]])

empty_flags = {}
def absent_term(T):
    if T.bit_count() == 1:
        return -T.bit_length()
    if T not in empty_flags:
        b = fresh()
        empty_flags[T] = b
        for j in indices(T):
            clause([-b, -(j+1)])
    return empty_flags[T]

def require_critical(j):
    x, y = arcs[j]
    clause([-(j+1), -highout[x], -highin[y]] +
           [absent_term(T) for T in options[j]])

def reachable(adj, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def adjacency(A):
    f, r = [0]*n, [0]*n
    for j in indices(A):
        x, y = arcs[j]
        f[x] |= 1 << y
        r[y] |= 1 << x
    return f, r

def connectivity_violations(f, r):
    cuts = set()
    for S in deletions:
        live = ALL ^ S
        root = (live & -live).bit_length() - 1
        R = reachable(f, root, live)
        if R != live:
            cuts.add(crossing(R, live ^ R))
        R = reachable(r, root, live)
        if R != live:
            cuts.add(crossing(live ^ R, R))
    return cuts

def audit(A, f):
    witnesses = {}
    for j in indices(A):
        x, y = arcs[j]
        H = f.copy()
        H[x] ^= 1 << y
        for S in deletions:
            if S & ((1 << x) | (1 << y)):
                continue
            live = ALL ^ S
            R = reachable(H, x, live)
            if not ((R >> y) & 1):
                assert crossing(R, live ^ R) & A == 1 << j
                witnesses[j] = (S, R)
                break
    return witnesses

all_j = set(range(m))
caps = [{j for j, (x, y) in enumerate(arcs)
         if any(6+3*i <= v < 9+3*i for v in (x, y))} for i in range(3)]
assert all(len(c) == 18 for c in caps)
private = set.union(*caps)
stages = [("connectivity control", set()),
          ("cap 0 incident arcs", caps[0]),
          ("caps 0,1 incident arcs", caps[0] | caps[1]),
          ("all private-incident arcs", private),
          ("all arcs including central", all_j)]
enforced = set()
learned = set()
for label, target in stages:
    for j in sorted(target - enforced):
        require_critical(j)
    enforced = target.copy()
    tries = 0
    while solver.solve():
        tries += 1
        A = sum(1 << (a-1) for a in solver.get_model() if 1 <= a <= m)
        f, r = adjacency(A)
        deg = [(f[v].bit_count(), r[v].bit_count()) for v in V]
        assert all(min(p) >= 3 and p != (3, 3) for p in deg)
        bad = connectivity_violations(f, r)
        if bad:
            assert not (bad & learned) and all((F & A) == 0 for F in bad)
            for F in sorted(bad):
                clause(j+1 for j in indices(F))
            learned.update(bad)
            continue
        cert = audit(A, f)
        assert all(j in cert for j in target if (A >> j) & 1)
        heavy = {j for j in indices(A)
                 if deg[arcs[j][0]][0] > 3 and deg[arcs[j][1]][1] > 3}
        print(label, "SAT; models tested", tries, "cumulative connectivity cuts",
              len(learned), "arcs", A.bit_count(), "critical", len(cert),
              "critical heavy / heavy", (len(heavy & cert.keys()), len(heavy)),
              "degree histogram (out,in)", sorted(Counter(deg).items()), flush=True)
        if len(cert) == A.bit_count():
            print("COUNTEREXAMPLE arcs:", [arcs[j] for j in indices(A)])
            print("121/121 deletion sets strongly connected; witnesses "
                  "(arc, deleted S, tail side U), W=complement(S union U):")
            for j, (S, U) in cert.items():
                print(arcs[j], list(indices(S)), list(indices(U)))
        break
    else:
        print(label, "UNSAT; models tested", tries, "cumulative connectivity cuts",
              len(learned), "; all stronger stages excluded", flush=True)
        break
solver.delete()
```
