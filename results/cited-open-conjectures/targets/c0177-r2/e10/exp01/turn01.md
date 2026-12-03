```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pysat.card import ITotalizer
from pysat.solvers import Solver

V = [''.join(p) for p in combinations('12345', 2)]
E = [(u, v) for u, v in combinations(range(10), 2) if set(V[u]).isdisjoint(V[v])]
T, seen, queue = set(), {0}, [0]
for u in queue:
    for v in range(10):
        e = tuple(sorted((u, v)))
        if e in E and v not in seen:
            T.add(e)
            seen.add(v)
            queue.append(v)
chords = sorted(set(E) - T)
assert len(T) == 9 and len(chords) == 6
print("Base order:", V, "chord order:", [(V[u], V[v]) for u, v in chords])

P = list(permutations(range(3)))
mul = [[P.index(tuple(a[b[i]] for i in range(3))) for b in P] for a in P]
inv = [row.index(0) for row in mul]
conj = [[mul[mul[g][p]][inv[g]] for p in range(6)] for g in range(6)]

@lru_cache(None)
def generates(S):
    reached, q = {0}, [0]
    for g in q:
        for p in S:
            h = mul[g][p]
            if h not in reached:
                reached.add(h)
                q.append(h)
    return len(reached) == 6

covered, reps = set(), []
for t in product(range(6), repeat=6):
    if t in covered or not generates(frozenset(t)):
        continue
    orbit = {tuple(row[p] for p in t) for row in conj}
    assert len(orbit) == 6 and not (orbit & covered)
    covered.update(orbit)
    reps.append(t)
assert len(reps) == 7623 and len(covered) == 45738
print("Permutation images:", P, "representatives:", len(reps), flush=True)

n = 30
radius = (1, 1, 2, 3)
def var(v, c):
    return 4*v + c + 1

static = []
for v in range(n):
    xs = [var(v, c) for c in range(4)]
    static.append(xs)
    static.extend([[-x, -y] for x, y in combinations(xs, 2)])

# Minimize the number of vertices of colour 3 for a comparable statistic.
# The final solve has no bound. In a cubic graph its 3-packing has size
# at most floor(30/4)=7, since the closed vertex neighbourhoods are disjoint.
with ITotalizer(lits=[var(v, 3) for v in range(n)], ubound=6, top_id=4*n) as tot:
    static.extend(tot.cnf.clauses)
    bounds = [[-x] for x in tot.rhs[:7]] + [[]]
assert len(bounds) == 8

conflicts = {(u, v, d): [[-var(u, c), -var(v, c)] for c in range(4) if d <= radius[c]]
             for u, v in combinations(range(n), 2) for d in (1, 2, 3)}

def solve(t):
    voltage = dict(zip(chords, t))
    adj = [[] for _ in range(n)]
    for u, v in E:
        p = P[voltage.get((u, v), 0)]
        for s in range(3):
            x, y = 3*u+s, 3*v+p[s]
            adj[x].append(y)
            adj[y].append(x)
    assert all(len(set(ns)) == len(ns) == 3 for ns in adj)

    D, clauses = [], static.copy()
    for u in range(n):
        d, q = [-1]*n, [u]
        d[u] = 0
        for x in q:
            for y in adj[x]:
                if d[y] == -1:
                    d[y] = d[x] + 1
                    q.append(y)
        assert len(q) == n
        D.append(d)
        for v in range(u+1, n):
            if d[v] <= 3:
                clauses.extend(conflicts[u, v, d[v]])

    with Solver(name='g3', bootstrap_with=clauses) as sat:
        for k, assumptions in enumerate(bounds):
            if sat.solve(assumptions=assumptions):
                model = {x for x in sat.get_model() if 0 < x <= 4*n}
                classes = [[v for v in range(n) if var(v, c) in model] for c in range(4)]
                assert sorted(v for cls in classes for v in cls) == list(range(n))
                for cls, r in zip(classes, radius):
                    assert all(D[x][y] > r for x, y in combinations(cls, 2))
                assert len(classes[3]) == k
                return k, tuple(next(c for c in range(4) if var(v, c) in model) for v in range(n))
    return None

hist, examples, negatives, digest = Counter(), {}, [], sha256()
for i, t in enumerate(reps, 1):
    ans = solve(t)
    if ans is None:
        negatives.append(t)
        print("UNRESTRICTED NEGATIVE:", t, flush=True)
    else:
        k, colouring = ans
        hist[k] += 1
        examples.setdefault(k, (t, ''.join(map(str, colouring))))
        digest.update(bytes(t) + bytes(colouring))
    if i % 2000 == 0:
        print("Processed:", i, "minimum-|B| counts:", sorted(hist.items()), flush=True)

print("Verified colourings:", sum(hist.values()), "negative count:", len(negatives))
print("Minimum-|B| histogram:", sorted(hist.items()))
print("First example at each minimum (tuple, base-major sheet-minor colouring):", sorted(examples.items()))
print("SHA256 of fixed-length tuple/witness byte records:", digest.hexdigest())
print("Negative tuples:", negatives)
```
