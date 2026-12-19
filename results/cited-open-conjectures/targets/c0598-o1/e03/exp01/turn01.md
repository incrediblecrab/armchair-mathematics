```python
from collections import Counter, deque
from itertools import combinations, product
from pysat.solvers import Minisat22

def search(q, d):
    P = [x for x in product(range(q), repeat=4) if next((a for a in x if a), 0) == 1]
    index = {x: i for i, x in enumerate(P)}
    n = len(P)
    allpts = (1 << n) - 1
    bits = [1 << i for i in range(n)]

    def indices(mask):
        while mask:
            b = mask & -mask
            yield b.bit_length() - 1
            mask ^= b

    def B(x, y):
        return (sum(x[i]*y[i] for i in range(3)) + d*x[3]*y[3]) % q

    def normalize(x):
        a = pow(next(v for v in x if v), -1, q)
        return tuple(v*a % q for v in x)

    perp = [sum(bits[j] for j, y in enumerate(P) if not B(x, y)) for x in P]
    adj = [allpts & ~(h | b) for h, b in zip(perp, bits)]
    reflect = []
    for v in P:
        if B(v, v):
            s = 2 * pow(B(v, v), -1, q)
            reflect.append([bits[index[normalize(tuple((a-s*B(x,v)*b) % q
                                                       for a,b in zip(x,v)))]]
                            for x in P])

    totals, orbits, connected = Counter(), Counter(), []
    clauses = Counter()
    with Minisat22() as sat:
        # A spanning set meets the complement of every projective hyperplane.
        for h in perp:
            sat.add_clause([i+1 for i in indices(allpts ^ h)])
        for i,j,k in combinations(range(n), 3):
            common = perp[i] & perp[j] & perp[k]
            w = common & ~(bits[i] | bits[j] | bits[k])
            clauses[(common.bit_count(), w.bit_count())] += 1
            sat.add_clause([-(i+1), -(j+1), -(k+1)] + [a+1 for a in indices(w)])

        while sat.solve():
            m = sum(bits[a-1] for a in sat.get_model() if 1 <= a <= n)
            assert all(m & ~h for h in perp)
            assert all(m & perp[i] & perp[j] & perp[k] & ~(bits[i]|bits[j]|bits[k])
                       for i,j,k in combinations(indices(m), 3))
            visited = m & -m
            while True:
                grow = visited
                for a in indices(visited):
                    grow |= adj[a] & m
                if grow == visited:
                    break
                visited = grow

            # Block the complete orbit under reflections, which generate O(B).
            seen, todo = {m}, deque([m])
            while todo:
                u = todo.popleft()
                sat.add_clause([-(i+1) if u & bits[i] else i+1 for i in range(n)])
                members = tuple(indices(u))
                for perm in reflect:
                    v = sum(perm[i] for i in members)
                    if v not in seen:
                        seen.add(v)
                        todo.append(v)
            totals[m.bit_count()] += len(seen)
            orbits[m.bit_count()] += 1
            if visited == m:
                connected.append((hex(min(seen)), len(seen)))
    print("q,d,n:", q,d,n, "triple counts (common,witness):", sorted(clauses.items()))
    print("spanning subsets by size:", sorted(totals.items()),
          "isometry orbits:", sorted(orbits.items()), "connected orbits:", connected, flush=True)

for d in (1, 2):
    search(3, d)
```
