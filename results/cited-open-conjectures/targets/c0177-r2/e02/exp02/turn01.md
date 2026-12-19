```python
from collections import Counter
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

def matchings(h):
    mate = [-1] * h
    def visit():
        if -1 not in mate:
            yield tuple(mate)
            return
        i = mate.index(-1)
        for j in range(i + 1, h):
            if mate[j] == -1:
                mate[i], mate[j] = j, i
                yield from visit()
                mate[i] = mate[j] = -1
    return list(visit())

def orbits(n, M):
    h, m = n // 2, len(M)
    index = {x: i for i, x in enumerate(M)}
    tables = {}
    for sign in (1, -1):
        for shift in range(h):
            p = [(sign * j + shift) % h for j in range(h)]
            row = []
            for x in M:
                y = [-1] * h
                for j in range(h):
                    y[p[j]] = p[x[j]]
                row.append(index[tuple(y)])
            tables[sign, shift] = row
    actions = []
    for sign in (1, -1):
        for t in range(n):
            # i -> sign*i+t on the full rim; an odd t exchanges the matchings.
            a = tables[sign, t // 2]
            b = tables[sign, ((t + sign) // 2) % h]
            actions.append((t % 2, a, b))
    seen = bytearray(m * m)
    for i in range(m):
        for j in range(m):
            if seen[i * m + j]:
                continue
            orbit = {(b[j] * m + a[i] if swap else a[i] * m + b[j])
                     for swap, a, b in actions}
            assert i * m + j in orbit and not any(seen[x] for x in orbit)
            for x in orbit:
                seen[x] = 1
            yield i, j, len(orbit)
    assert all(seen)

def graph(n, e, o):
    return [{(v - 1) % n, (v + 1) % n,
             2 * (o if v % 2 else e)[v // 2] + v % 2} for v in range(n)]

def verify(g, colours):
    # Independent check: grow balls from each vertex in the intact graph.
    for u, c in enumerate(colours):
        ball = {u}
        for _ in range((1, 1, 2, 3)[c]):
            ball |= {w for v in ball for w in g[v]}
        assert all(v == u or colours[v] != c for v in ball)

def edges(x, p):
    return [(2*i+p, 2*j+p) for i, j in enumerate(x) if i < j]

def search(n):
    start = monotonic()
    h = n // 2
    M = matchings(h)
    assert len(M) == {16: 105, 20: 945}[n]
    antipodal = tuple((j + h//2) % h for j in range(h))
    g = graph(n, antipodal, antipodal)
    control = [None] * n
    control[0], control[h] = 2, 3
    for root in range(n):
        if control[root] is not None:
            continue
        control[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for w in g[v]:
                if control[w] is None:
                    control[w] = 1 - control[v]
                    stack.append(w)
    verify(g, control)
    print("Mobius control", n, ''.join(map(str, control)), flush=True)

    def var(v, c):
        return 4*v + c + 1
    base = []
    for v in range(n):
        row = [var(v, c) for c in range(4)]
        base.append(row)
        base.extend([[-a, -b] for a, b in combinations(row, 2)])
        # The first ordinary-coloured vertex can always take colour 0.
        base.append([-var(v, 1)] + [var(u, 0) for u in range(v)])
    limit = n // 4  # any two colour-3 vertices have cyclic gaps at least four
    with ITotalizer(lits=[var(v, 3) for v in range(n)],
                    ubound=limit, top_id=4*n) as tot:
        base.extend(tot.cnf.clauses)
        rhs = tuple(tot.rhs)
    bad = [[[(-var(v, c), -var(w, c)) for w in range(n)]
            for v in range(n)] for c in range(4)]
    reps, labelled = Counter(), Counter()
    hardest = -1
    for count, (i, j, weight) in enumerate(orbits(n, M), 1):
        g = graph(n, M[i], M[j])
        ball2 = [s.union(*(g[u] for u in s)) for s in g]
        ball3 = [s.union(*(ball2[u] for u in s)) for s in g]
        cnf = base.copy()
        for c, balls in enumerate((g, g, ball2, ball3)):
            cnf.extend(bad[c][v][w] for v, s in enumerate(balls) for w in s if v < w)
        with Minisat22(bootstrap_with=cnf) as solver:
            for k in range(limit + 1):
                if solver.solve(assumptions=[-rhs[k]] if k < limit else []):
                    pos = set(solver.get_model())
                    col = [next(c for c in range(4) if var(v, c) in pos) for v in range(n)]
                    assert col.count(3) == k
                    verify(g, col)
                    break
            else:
                print("APPARENT NEGATIVE", n, i, j,
                      edges(M[i], 0), edges(M[j], 1), flush=True)
                return False
        reps[k] += 1
        labelled[k] += weight
        if k > hardest:
            hardest = k
            print("new maximum minimum |B|", n, k, "even", edges(M[i], 0),
                  "odd", edges(M[j], 1), "colouring", ''.join(map(str, col)), flush=True)
        if count % 5000 == 0:
            print("progress", n, count, "seconds", round(monotonic()-start, 1), flush=True)
    assert sum(labelled.values()) == len(M)**2
    print("COMPLETE", n, "representatives", sum(reps.values()),
          "by minimum |B|", sorted(reps.items()),
          "labelled by minimum |B|", sorted(labelled.items()),
          "seconds", round(monotonic()-start, 1), flush=True)
    return True

if search(16):
    search(20)
```
