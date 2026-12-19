```python
from itertools import product, permutations
from functools import lru_cache

# Three-row band cut open at a column: consecutive columns are paths.
# In each square, digit d chooses diagonal d&1 and marks a subset d>>1
# of the two triangular faces. A mark stacks one new degree-three vertex.
h = 3
vertical = (1, 2, 1)
perms = list(permutations(range(4)))
pm = [[sum(1 << p[i] for i in range(4) if m >> i & 1)
       for m in range(16)] for p in perms]

def assignments(n):
    def rec(t, k):
        if len(t) == n:
            yield t
        else:
            for x in range(min(k + 1, 4)):
                yield from rec(t + (x,), max(k, x + 1))
    return list(rec((), 0))

@lru_cache(None)
def orientations(c):
    images = [tuple(p[x] for x in c) for p in perms]
    z = min(images)
    return z, tuple(i for i, t in enumerate(images) if t == z)

@lru_cache(None)
def profile(c, m, d):
    z, ii = orientations(c)
    return (z, min(tuple(pm[i][x] for x in m) for i in ii), d)

def patch(n, edges, faces, sides):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for f in faces:
        assert all(b in adj[a] for a in f for b in f if a != b)
    deg = [len(adj[v]) + sum(v in f for f in faces) for v in range(n)]
    inside = set(range(n)).difference(*sides)
    ds = [tuple(min(3 - vertical[j], deg[v] - vertical[j])
                for j, v in enumerate(side)) for side in sides]
    ans = set()
    for c in colors[n]:
        missing = [15 ^ ((1 << c[a]) | (1 << c[b]) | (1 << c[e]))
                   for a, b, e in faces]
        if any(m.bit_count() != 1 for m in missing):
            continue
        masks = [0] * n
        for v in range(n):
            for u in adj[v]:
                masks[v] |= 1 << c[u]
        # Giving a guard the missing fourth color satisfies all three
        # corners, so this normalization loses no globally feasible graph.
        for f, m in zip(faces, missing):
            for v in f:
                masks[v] |= m
        if any(masks[v].bit_count() < min(3, deg[v]) for v in inside):
            continue
        ans.add(tuple(profile(tuple(c[v] for v in s),
                              tuple(15 if masks[v].bit_count() >= 3 else masks[v]
                                    for v in s), d)
                      for s, d in zip(sides, ds)))
    return ans

colors = {n: assignments(n) for n in (3, 4, 6)}
L, R = tuple(range(h)), tuple(range(h, 2*h))
path = [(i, i+1) for i in range(h-1)]
caps = {"open": {a for a, in patch(h, path, [], [L])}}
for m in range(4):
    caps["fan" + str(m)] = {
        a for a, in patch(4, path + [(i, 3) for i in L],
                          [(i, i+1, 3) for i in range(2) if m >> i & 1], [L])}

tiles = {}
for word in product(range(8), repeat=2):
    edges = path + [(a+h, b+h) for a, b in path] + list(zip(L, R))
    marked = []
    for i, d in enumerate(word):
        a, b, c, e = i, i+h, i+h+1, i+1
        if d & 1:
            edges.append((b, e))
            ff = [(a, b, e), (b, c, e)]
        else:
            edges.append((a, c))
            ff = [(a, b, c), (a, c, e)]
        marked.extend(f for j, f in enumerate(ff) if d & (2 << j))
    tiles[word] = patch(6, edges, marked, [L, R])

P = sorted(set.union(*caps.values()) |
           {s for rel in tiles.values() for pair in rel for s in pair})
idx = {s: i for i, s in enumerate(P)}
def bits(s):
    return sum(1 << idx[v] for v in s)
def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def fits(s, t):
    c, m, d = s
    z, k, e = t
    if c != z:
        return False
    quota = tuple(min(3, vertical[j] + d[j] + e[j]) for j in L)
    return any(all((m[j] | pm[i][k[j]]).bit_count() >= quota[j] for j in L)
               for i in orientations(c)[1])

joins = [sum(1 << j for j, t in enumerate(P) if fits(s, t)) for s in P]
def apply(rows, x):
    y = 0
    for i in indices(x):
        y |= rows[i]
    return y

T = {}
for tile, rel in tiles.items():
    rows = [0] * len(P)
    for a, b in rel:
        rows[idx[a]] |= 1 << idx[b]
    T[tile] = [apply(rows, x) for x in joins]
capbits = {k: bits(s) for k, s in caps.items()}
accept = {k: sum(1 << i for i, x in enumerate(joins) if x & b)
          for k, b in capbits.items()}
print("cap profile counts", {k: len(v) for k, v in caps.items()})
print("panels, half-profiles, min/max panel orbit pairs",
      len(T), len(P), min(map(len, tiles.values())), max(map(len, tiles.values())))

def check(x, origin):
    for k, b in accept.items():
        if not (x & b):
            print("DISJOINT", origin, "right cap", k, "reachable", x.bit_count(),
                  "right acceptance", b.bit_count(), flush=True)
            raise SystemExit

def minimal(D):
    out = {}
    for x in sorted(D, key=int.bit_count):
        if not any((y & x) == y for y in out):
            out[x] = D[x]
    return out

first = {}
for k, b in capbits.items():
    for tile, rows in T.items():
        x = apply(rows, b)
        origin = (k, (tile,))
        check(x, origin)
        first.setdefault(x, origin)
pool = minimal(first)
print("length 1: distinct reachable sets, inclusion-minimal sets",
      len(first), len(pool), flush=True)
for step in range(2, 17):
    D = dict(pool)
    for s, (k, w) in pool.items():
        for tile, rows in T.items():
            x = apply(rows, s)
            if x not in D:
                origin = (k, w + (tile,))
                check(x, origin)
                D[x] = origin
    new = minimal(D)
    print("depth", step, "antichain", len(new), "smallest forward set",
          min(x.bit_count() for x in new), "minimum right-cap intersection",
          min((x & b).bit_count() for x in new for b in accept.values()), flush=True)
    if new.keys() == pool.keys():
        # All first-layer sets contain a pool member. Every successor
        # of every member contains a member, and every member accepts.
        assert all(any(s & x == s for s in pool) for x in first)
        print("INDUCTIVE CLOSURE: every nonempty panel word, every ordered cap pair")
        break
    pool = new
```
