```python
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(g, m):
    n = len(g)
    return tuple(a | (((m >> i) & 1) << n) for i, a in enumerate(g)) + (m,)

def has_p6(g):
    def grow(v, used, blocked, length):
        if length == 6:
            return True
        return any(grow(w, used | (1 << w), blocked | g[v], length + 1)
                   for w in bits(g[v] & ~(used | blocked)))
    return any(grow(v, 1 << v, 0, 1) for v in range(len(g)))

def extensions(g):
    # Starting with a P6-free graph, forbid precisely the masks which create
    # a P6 through the new vertex. Deleting it leaves one or two path components.
    n = len(g)
    full = (1 << n) - 1
    ok = bytearray([1]) * (full + 1)
    for S in combinations(range(n), 5):
        s = sum(1 << v for v in S)
        left = s
        ends = []
        while left:
            comp = front = left & -left
            while front:
                w = (front & -front).bit_length() - 1
                front ^= 1 << w
                new = g[w] & s & ~comp
                comp |= new
                front |= new
            left &= ~comp
            deg = [(v, (g[v] & comp).bit_count()) for v in bits(comp)]
            if max(d for _, d in deg) > 2 or sum(d for _, d in deg) != 2 * (len(deg) - 1):
                ends = []
                break
            ends.append([1 << v for v, d in deg if d <= 1])
        if len(ends) not in (1, 2):
            continue
        required = [sum(z) for z in product(*ends)]
        outside = full ^ s
        t = outside
        while True:
            for a in required:
                ok[t | a] = 0
            if t == 0:
                break
            t = (t - 1) & outside
    return ok

def game(g, masks, adj):
    # Types 0..7 are actual named vertices; the rest are outside vertices.
    n = len(g)
    profiles = [g[i] | (1 << i) for i in range(n)] + masks
    cops = list(combinations_with_replacement(range(n), 3))
    ix = {c:i for i,c in enumerate(cops)}
    moves = [sorted({ix[tuple(sorted(d))] for d in product(*(bits(profiles[v]) for v in c))})
             for c in cops]
    T = []
    for c in cops:
        occupied = sum(1 << v for v in set(c))
        T.append(sum(1 << j for j,m in enumerate(profiles) if not m & occupied))
    B = ix[(1,3,5)]
    A = ix[(0,2,4)]
    history = []
    while True:
        history.append((sum(t.bit_count() for t in T), sum(bool(t) for t in T),
                        bool(T[A] & (1 << 6)), bool(T[B] & (1 << 7))))
        pred = [sum(1 << j for j,a in enumerate(adj) if a & t) for t in T]
        U = T.copy()
        for i, ds in enumerate(moves):
            for d in ds:
                U[i] &= pred[d]
                if not U[i]:
                    break
        if U == T:
            return history, [c for c,t in zip(cops,T) if not t]
        T = U

cycle = tuple((1 << ((v+1)%6)) | (1 << ((v-1)%6)) for v in range(6))
A, B = 21, 42
seeds = defaultdict(list)
failed = []
for x in range(1,64):
    if x & A or x.bit_count() < 2:
        continue
    for y in range(1,64):
        if y & B or y.bit_count() < 2:
            continue
        g = add(add(cycle,x), y | 64)
        if has_p6(g):
            failed.append((x,y))
            continue
        def perm(m,h,d):
            return sum(1 << ((h+d*v)%6) for v in bits(m))
        rep = min((perm(x,h,d),perm(y,h,d)) for h in (0,2,4) for d in (-1,1))
        seeds[rep].append((x,y))

print("labeled seeds:", sum(map(len,seeds.values())), "rejected:", failed)
print("history entries: (safe states, nonempty named openings, (A,x) survives, (B,y) survives)")
for (x,y), orbit in sorted(seeds.items()):
    g = add(add(cycle,x),y | 64)
    ok = extensions(g)
    masks = [m for m in range(256) if m & 63 and ok[m]]
    assert all(bool(ok[m]) == (not has_p6(add(g,m))) for m in range(256))
    adj = [g[i] | (1 << i) for i in range(8)] + [0]*len(masks)
    for j,m in enumerate(masks,8):
        adj[j] = m | (1 << j)
        for v in bits(m):
            adj[v] |= 1 << j
        ok2 = extensions(add(g,m))
        for k,t in enumerate(masks,8):
            if k >= j:
                break
            if ok2[t | 256]:
                adj[j] |= 1 << k
                adj[k] |= 1 << j
    hist, wins = game(g,masks,adj)
    print("seed", (x,y), "multiplicity", len(orbit), "outside types", len(masks),
          "distinct outside type edges", sum((a >> 8).bit_count()-1 for a in adj[8:])//2,
          "history", hist, "first winning opening", next(iter(wins), None), flush=True)
```
