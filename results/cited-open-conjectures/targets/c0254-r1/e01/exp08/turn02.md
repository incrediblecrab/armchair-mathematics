```python
from itertools import combinations
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

# Independent vertex-level check for the longer shifts. The core neighbor
# is present for the socket constraint but is not counted in the arm.
E = (0, 1, 2, 0, 3)

def arm(n):
    def v(i, side, j):
        return 1 + 10*(i % n) + 5*side + j % 5
    socket, core = 10*n+1, 10*n+2
    adj = {u: set() for u in range(1, core+1)}
    def edge(u, w):
        assert u != w and w not in adj[u]
        adj[u].add(w)
        adj[w].add(u)
    rings = []
    for i in range(n):
        for side, step in enumerate((1, 2)):
            ring = [v(i, side, j) for j in range(5)]
            rings.append(ring)
            for j, u in enumerate(ring):
                edge(u, ring[(j+step) % 5])
        for j, delta in enumerate(E):
            u, w = v(i, 0, j), v(i+delta, 1, j)
            if (i, j) == (0, 0):
                edge(u, socket)
                edge(socket, w)
            else:
                edge(u, w)
    edge(socket, core)
    assert all(len(adj[u]) == 3 for u in range(1, socket+1))
    cnf = [[socket]]
    for u in range(1, socket+1):
        for x, y in combinations(adj[u], 2):
            cnf.extend(([u, x, y], [-u, -x, -y]))
    # A valid pentagon has 2 or 3 black vertices. A majority literal
    # therefore adds exactly one to its black count above the baseline 2.
    maj = []
    for i, ring in enumerate(rings, core+1):
        maj.append(i)
        for x, y, z in combinations(ring, 3):
            cnf.extend(([-x, -y, -z, i], [x, y, z, -i]))
    return cnf, adj, socket, core, maj

def spectrum(n, deadline):
    cnf, adj, socket, core, maj = arm(n)
    out = {c: {} for c in (0, 1)}
    example = {}
    m = len(maj)
    with ITotalizer(lits=maj, ubound=m, top_id=max(maj)) as pos, \
         ITotalizer(lits=[-p for p in maj], ubound=m, top_id=pos.top_id) as neg, \
         Glucose4(bootstrap_with=cnf + pos.cnf.clauses + neg.cnf.clauses) as sat:
        for t in sorted(range(m+1), key=lambda t: abs(2*t-m+1)):
            D = 2*t-m+1
            bounds = ([ -pos.rhs[t] ] if t < m else []) + (
                     [ -neg.rhs[m-t] ] if t > 0 else [])
            for c in (1, 0):
                if c == 0 and out[1].get(D) is True:
                    # Turning a black core neighbor white can only relax
                    # the monochromatic-degree bound at the black socket.
                    out[0][D] = True
                    continue
                if monotonic() >= deadline:
                    out[c][D] = None
                    continue
                sat.conf_budget(20000)
                ans = sat.solve_limited(assumptions=bounds + [core if c else -core])
                out[c][D] = ans
                if ans is True:
                    b = {x for x in sat.get_model() if x > 0}
                    assert socket in b and (core in b) == bool(c)
                    assert 2*sum(u in b for u in range(1, socket+1))-socket == D
                    assert all(sum((u in b) == (w in b) for w in adj[u]) <= 1
                               for u in range(1, socket+1))
                    if n == 3 and c == 1 and abs(D) == 1:
                        example[D] = [
                            tuple(sum(1 << j for j in range(5)
                                      if 1+10*i+5*s+j in b) for s in (0, 1))
                            for i in range(n)]
    return out, example

deadline = monotonic()+235
sizes = list(range(3, 18, 2))
usable = []
for n in sizes:
    out, example = spectrum(n, deadline)
    domain = set(range(1-2*n, 2*n+2, 2))
    print("n =", n, "black socket; D domain", (min(domain), max(domain)), "step 2")
    for c in (0, 1):
        assert set(out[c]) == domain
        print(" core", c, "UNSAT", sorted(d for d in domain if out[c][d] is False),
              "unknown", sorted(d for d in domain if out[c][d] is None),
              "(all others SAT)")
    if example:
        print(" n=3 witnesses (outer mask, inner mask), core=socket=black:", example)
    if all(out[1][d] is True for d in (-1, 1)):
        usable.append(n)

# All sockets are taken opposite their core vertex. The core contribution
# must be cancelled by attainable signed arm differences, not by cut size.
def closure(corecols, coreedges, attachments, ds):
    colors = corecols + tuple(1-corecols[u] for u in attachments)
    edges = list(coreedges) + [(u, len(corecols)+i) for i, u in enumerate(attachments)]
    for u in range(len(corecols)):
        if sum(colors[x] == colors[y] for x, y in edges if u in (x, y)) > 1:
            return False
    return sum(2*c-1 for c in corecols) + sum(ds) == 0

assert closure((1,1,0), ((0,1),(1,2),(2,0)), (0,1,2), (-1,-1,1))
assert closure((1,0,1,0), ((0,1),(1,2),(2,3),(3,0)), (0,1,2,3), (-1,1,-1,1))
assert closure((1,0), ((0,1),), (0,0,1,1), (-1,-1,1,1))
print("strongly pinned +/-1 both attainable at", usable)
for name, k in (("triangle",3), ("square",4), ("adjacent two-vertex core",4)):
    print(name, "increasing tuples certified minimum |D|=0:",
          sum(1 for _ in combinations(usable,k)))
```
