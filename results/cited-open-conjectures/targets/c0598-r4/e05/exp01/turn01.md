```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache

# A forbidden one- or two-vertex extension is witnessed on exactly six vertices.
def code(g, S):
    return sum(((g[v] >> w) & 1) << j
               for j, (v, w) in enumerate(combinations(S, 2)))

bad1, bad2 = {}, {}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    g = [0] * 6
    for v, w in zip(p, p[1:]):
        g[v] |= 1 << w
        g[w] |= 1 << v
    bad1.setdefault(code(g, range(5)), set()).add(g[5] & 31)
    if g[4] & 32:  # distinguished exterior vertices are adjacent
        bad2.setdefault((code(g, range(4)), g[4] & 15), set()).add(g[5] & 15)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def project(m, S):
    return sum(((m >> v) & 1) << i for i, v in enumerate(S))

@lru_cache(None)
def classes(n, S):
    out = [0] * (1 << len(S))
    for m in range(1 << n):
        out[project(m, S)] |= 1 << m
    return out

def append(g, m):
    return tuple(a | (((m >> v) & 1) << len(g)) for v, a in enumerate(g)) + (m,)

H = tuple((1 << ((i-1) % 6)) | (1 << ((i+1) % 6)) for i in range(6))

@lru_cache(None)
def types(g):
    n = len(g)
    ok = (1 << (1 << n)) - 1
    for S in combinations(range(n), 5):
        for a in bad1.get(code(g, S), ()):
            ok &= ~classes(n, S)[a]
    return ok

@lru_cache(None)
def board(g, omitted=()):
    n = len(g)
    ok = types(g)
    for m in omitted:
        ok &= ~(1 << m)
    masks = tuple(bits(ok))
    edges = {m: ok for m in masks}
    for S in combinations(range(n), 4):
        h = code(g, S)
        c = classes(n, S)
        for a in range(16):
            ban = sum(c[b] for b in bad2.get((h, a), ()))
            if ban:
                for m in bits(c[a] & ok):
                    edges[m] &= ~ban

    # Type IDs 0..n-1 are individual vertices; n+m is any unnamed
    # vertex of mask m. The robber may always pass, including at mask 0.
    adj = [a | (1 << i) for i, a in enumerate(g)] + [0] * (1 << n)
    for m in masks:
        t = 1 << (n+m)
        adj[n+m] = m | ((edges[m] | (1 << m)) << n)
        for v in bits(m):
            adj[v] |= t
    U = (1 << n) - 1
    universe = U | (ok << n)
    placements = list(combinations_with_replacement(range(n), 3))
    ix = {C:i for i, C in enumerate(placements)}
    moves, W = [], []
    for C in placements:
        a, b, c = C
        W.append(universe & ~(adj[a] | adj[b] | adj[c]))
        moves.append(tuple({ix[tuple(sorted(d))] for d in
                            product(*(tuple(bits(adj[v] & U)) for v in C))}))
    layers = [tuple(W)]
    while True:
        cache = {}
        near = []
        for s in W:
            if s not in cache:
                h = 0
                for r in bits(s):
                    h |= adj[r]
                cache[s] = h
            near.append(cache[s])
        new = []
        for i, s in enumerate(W):
            for d in moves[i]:
                s &= near[d]
                if not s:
                    break
            new.append(s)
        if new == W:
            break
        W = new
        layers.append(tuple(W))
    return adj, ix, layers

def rank(g, C, r, omitted=()):
    _, ix, layers = board(g, omitted)
    i = ix[tuple(sorted(C))]
    return next((t for t, W in enumerate(layers, 1) if not ((W[i] >> r) & 1)), None)

def label(t, n):
    return ("v" + str(t)) if t < n else ("m" + str(t-n))

C0 = (1, 2, 3)
adj, ix, layers = board(H)
assert (layers[0][ix[C0]] >> 5) & 1
print("Single exterior masks including zero:", types(H).bit_count())
print("Forced position, cycle-confined fixed-point rank:", rank(H, C0, 5))
for name, D in (("pincer", (0,2,4)), ("left train", (0,1,2)), ("right train", (2,3,4))):
    replies = list(bits(adj[5] & layers[0][ix[D]]))
    print(name, "safe replies; capture ranks after naming the reply (None = abstract survivor):")
    for t in replies:
        if t < 6:
            print(" ", label(t, 6), rank(H, D, t))
        else:
            m = t - 6
            K = append(H, m)
            print(" ", label(t, 6), rank(K, D, 6),
                  "can have adjacent cycle-zero:", bool((types(K) >> 64) & 1))
            if name == "pincer" and ((types(K) >> 64) & 1):
                # In a fixed graph, either no such z exists, or we may name one.
                Kz = append(K, 64)
                print("   if none exists:", rank(K, D, 6, (64,)),
                      "; if one z is named:", rank(Kz, D, 6))
                print("   from x after odd shift to (1,3,5) and reply z:",
                      rank(Kz, (1,3,5), 7))
```
