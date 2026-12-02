```python
from itertools import permutations, combinations
from collections import Counter
from hashlib import sha256
import numpy as np
from pysat.solvers import Minisat22

V = tuple(range(6))
P = tuple(12**i for i in V)
N = 12**6
R = (1, 1, 2, 3)

def canonical(c):
    k = c.index(min(c))
    a = c[k:] + c[:k]
    return min(a, a[:1] + a[:0:-1])

orders = [sorted({canonical(c) for c in permutations(x for x in V if x != i)})
          for i in V]
assert all(len(row) == 12 for row in orders)
index = [{c: k for k, c in enumerate(row)} for row in orders]

# Each entry contributes one base-12 digit at its relabelled position.
action = np.empty((6, 12, 720), dtype=np.int32)
for h, p in enumerate(permutations(V)):
    for i in V:
        j = p[i]
        for k, c in enumerate(orders[i]):
            image = canonical(tuple(p[x] for x in c))
            action[i, k, h] = P[j] * index[j][image]

def var(v, c):
    return 4*v + c + 1

base = []
for v in range(30):
    xs = [var(v, c) for c in range(4)]
    base.append(xs)
    base.extend([ -a, -b ] for a, b in combinations(xs, 2))

single = []
for i in V:
    xs = [var(5*i+k, c) for k in range(5) for c in (2, 3)]
    single.append(xs)
    single.extend([-a, -b] for a, b in combinations(xs, 2))

def test(rows):
    adj = []
    for i, row in enumerate(rows):
        for k, j in enumerate(row):
            adj.append((5*i+(k-1)%5, 5*i+(k+1)%5, 5*j+rows[j].index(i)))
    assert all(len(set(ns)) == 3 and all(v in adj[w] for w in ns)
               for v, ns in enumerate(adj))

    distances = []
    clauses = base.copy()
    for u in range(30):
        d = [-1]*30
        d[u] = 0
        q = [u]
        for v in q:
            for w in adj[v]:
                if d[w] == -1:
                    d[w] = d[v]+1
                    q.append(w)
        assert len(q) == 30
        distances.append(d)
        for v in range(u):
            for c, radius in enumerate(R):
                if d[v] <= radius:
                    clauses.append([-var(u, c), -var(v, c)])

    for status, extra in (("single", single), ("needs_double", [])):
        with Minisat22(bootstrap_with=clauses+extra) as s:
            if not s.solve():
                continue
            positive = {x for x in s.get_model() if x > 0}
        colors = []
        for v in range(30):
            cs = [c for c in range(4) if var(v, c) in positive]
            assert len(cs) == 1
            colors.append(cs[0])
        mins = tuple(min((distances[u][v] for u, v in combinations(range(30), 2)
                          if colors[u] == colors[v] == c), default=31)
                     for c in range(4))
        assert all(m > r for m, r in zip(mins, R))
        hits = [sum(c >= 2 for c in colors[5*i:5*i+5]) for i in V]
        assert all(1 <= n <= 2 for n in hits)
        assert (max(hits) == 1) == (status == "single")
        return status, tuple(colors), mins
    return "unrestricted_UNSAT", (), ()

def words(colors):
    return " ".join("".join(map(str, colors[5*i:5*i+5])) for i in V)

# Infinity is 5. Seed witness is printed in the supplied, unnormalised orders.
seed = tuple((5, (i+1)%5, (i+3)%5, (i+2)%5, (i-1)%5) for i in range(5)) + ((0,1,2,3,4),)
ss, sc, sm = test(seed)
print("seed:", seed, ss, words(sc), "class minimum distances:", sm, flush=True)

marked = np.zeros(N, dtype=bool)
counts, weighted, orbit_sizes = Counter(), Counter(), Counter()
digest = sha256()
for t in range(N):
    if marked[t]:
        continue
    digits = tuple(t//p % 12 for p in P)
    orbit = np.unique(sum(action[i, digits[i]] for i in V))
    assert orbit[0] == t and not marked[orbit].any()
    marked[orbit] = True
    rows = tuple(orders[i][digits[i]] for i in V)
    status, colors, mins = test(rows)
    counts[status] += 1
    weighted[status] += len(orbit)
    orbit_sizes[len(orbit)] += 1
    digest.update(bytes(digits) + bytes(colors))
    if status != "single" and (counts[status] == 1 or status == "unrestricted_UNSAT"):
        print("exception:", t, "orbit size:", len(orbit), status, rows,
              words(colors), mins, flush=True)

assert marked.all() and sum(weighted.values()) == N
print("orbit representatives:", dict(counts))
print("labelled order tuples:", dict(weighted))
print("orbit size -> number of orbits:", sorted(orbit_sizes.items()))
print("checked digits-and-witnesses SHA256:", digest.hexdigest())
```
