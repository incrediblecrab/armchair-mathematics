```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def find_p6(adj):
    def extend(path, available):
        v = path[-1]
        nxt = available & adj[v]
        if len(path) == 5:
            if nxt:
                return path + ((nxt & -nxt).bit_length() - 1,)
            return None
        rest = available & ~adj[v]
        for w in bits(nxt):
            p = extend(path + (w,), rest)
            if p is not None:
                return p
        return None
    full = (1 << len(adj)) - 1
    for v in range(len(adj)):
        p = extend((v,), full ^ (1 << v))
        if p is not None:
            return p
    return None

def covers(h):
    # Choose one private hole vertex for each member of an irredundant
    # cover. Assign every other column a nonempty subset of the witnesses.
    # A single witness may cover any number of hole vertices.
    out = set()
    for m in range(1, h + 1):
        for private in combinations(range(h), m):
            other = sorted(set(range(h)) - set(private))
            for cols in product(range(1, 1 << m), repeat=len(other)):
                T = [1 << x for x in private]
                for x, col in zip(other, cols):
                    for i in bits(col):
                        T[i] |= 1 << x
                out.add(tuple(sorted(T)))
    return out

def trace_ok(t, h):
    if h == 4:
        return True
    for i in range(h):
        for step in (1, -1):
            p = [(i + j*step) % h for j in range(4)]
            if (t >> p[0]) & 1 and not any((t >> x) & 1 for x in p[1:]):
                return False
    return True

def perm_tables(h):
    return [tuple(sum(1 << ((s*i + j) % h) for i in bits(t))
                  for t in range(1 << h))
            for s in (1, -1) for j in range(h)]

def coloured_seeds(h, cov):
    tables = perm_tables(h)
    shapes = {min(tuple(sorted(tab[t] for t in T)) for tab in tables)
              for T in cov if all(trace_ok(t, h) for t in T)}
    for T in sorted(shapes, key=lambda x: (len(x), x)):
        aut = [tab for tab in tables if tuple(sorted(tab[t] for t in T)) == T]
        for sides in product(range(2), repeat=len(T)):
            if sides[0]:
                continue
            sig = tuple(zip(T, sides))
            if sig == min(tuple(sorted((tab[t], s ^ flip) for t, s in sig))
                          for tab in aut for flip in range(2)):
                yield sig

def completion(h, sig):
    # Hole 0..h-1; pinned guards h,h+1 miss the hole; then witnesses.
    sides = (0, 1) + tuple(s for _, s in sig)
    n = h + len(sides)
    base = [0]*n
    def add(adj, x, y):
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    for x in range(h):
        add(base, x, (x + 1) % h)
    for i, (t, _) in enumerate(sig, h + 2):
        for x in bits(t):
            add(base, i, x)
    var = {}
    for i, j in combinations(range(len(sides)), 2):
        if sides[i] != sides[j]:
            add(base, h+i, h+j)
        else:
            var[h+i, h+j] = len(var) + 1
    def graph(on):
        adj = base[:]
        for (x, y), z in var.items():
            if z in on:
                add(adj, x, y)
        return adj
    for on in (set(var.values()), set()):
        adj = graph(on)
        if find_p6(adj) is None:
            return True
    # The clause blocks exactly the assignments preserving this ordered
    # induced path on these six vertices, irrespective of all other edges.
    with Solver(name='g3') as sol:
        for z in var.values():
            sol.add_clause([z, -z])
        while sol.solve():
            on = {z for z in sol.get_model() if z > 0}
            p = find_p6(graph(on))
            if p is None:
                return True
            clause = []
            for x, y in combinations(sorted(p), 2):
                z = var.get((x, y))
                if z is not None:
                    clause.append(-z if z in on else z)
            sol.add_clause(clause)
    return False

assert find_p6([2,5,10,20,40,16]) is not None
assert find_p6([34,5,10,20,40,17]) is None
for h in (4, 5, 6):
    cov = covers(h)
    seeds = list(coloured_seeds(h, cov))
    before = Counter(len(s) for s in seeds)
    after = Counter(len(s) for s in seeds if completion(h, s))
    print("C", h, "allowed nonempty traces", sum(trace_ok(t,h) for t in range(1,1<<h)),
          "labelled irredundant covers before trace test", len(cov),
          "coloured cover orbits after trace test", sorted(before.items()),
          "orbits admitting a P6-free edge completion", sorted(after.items()), flush=True)
```
