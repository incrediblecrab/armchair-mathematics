```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

V = list(combinations(range(5), 2))
idx = {a: i for i, a in enumerate(V)}
N = [sum(1 << j for j, b in enumerate(V) if set(a).isdisjoint(b)) for a in V]
U = 1023

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def haspath(g, k):
    def dfs(v, allowed, left):
        opts = g[v] & allowed
        if left == 1:
            return bool(opts)
        rest = allowed & ~g[v] & ~(1 << v)
        return any(dfs(w, rest, left - 1) for w in bits(opts))
    return any(dfs(v, ((1 << len(g)) - 1) ^ (1 << v), k - 1) for v in range(len(g)))

def joined(a, b):
    vs = [(h, i, p) for h, layer in enumerate((a, b))
          for i, m in enumerate(layer) for p in bits(m)]
    return [sum(1 << j for j, (l, y, q) in enumerate(vs)
                if i != j and ((h == l and (x == y or N[x] & (1 << y)))
                               or (h != l and p == q != 0)))
            for i, (h, x, p) in enumerate(vs)]

def attractor(g, t):
    # W[C] is the bitset of robber starts capturable in <= d cop turns
    # from ordered cop placement C. Every coordinate permits passing.
    n = len(g)
    full = np.uint64((1 << n) - 1)
    D = [v | (1 << i) for i, v in enumerate(g)]
    moves = [list(bits(m)) for m in D]
    ids = np.array([1 << i for i in range(n)], dtype=np.uint64)
    closed = np.array(D, dtype=np.uint64)
    occ = np.zeros((n,)*t, dtype=np.uint64)
    W = np.zeros_like(occ)
    for i in range(t):
        sh = (1,)*i + (n,) + (1,)*(t-i-1)
        occ |= ids.reshape(sh)
        W |= closed.reshape(sh)
    tables = []
    for off in range(0, n, 8):
        tab = [0] * (1 << min(8, n-off))
        for m in range(1, len(tab)):
            u = m & -m
            tab[m] = tab[m ^ u] | D[off + u.bit_length()-1]
        tables.append(np.array(tab, dtype=np.uint64))
    d = 1
    while True:
        if np.any(W == full):
            return d
        # A robber-to-move state is good if occupied or every reply is good.
        bad = full ^ W
        dilated = np.zeros_like(bad)
        for j, tab in enumerate(tables):
            dilated |= tab[((bad >> np.uint64(8*j)) & np.uint64(255)).astype(np.intp)]
        Z = occ | (full ^ dilated)
        # Existentially quantify a simultaneous move, one coordinate at a time.
        for axis in range(t):
            A = np.moveaxis(Z, axis, 0)
            B = np.empty_like(A)
            for i, M in enumerate(moves):
                B[i] = np.bitwise_or.reduce(A[M], axis=0)
            Z = np.moveaxis(B, 0, axis)
        if np.array_equal(Z, W):
            return None
        assert np.all((Z & W) == W)
        W = Z
        d += 1

def copnum(g):
    for t in (1, 2, 3):
        d = attractor(g, t)
        if d is not None:
            return t, d
    return 4, None  # signifies >=4, not necessarily exactly 4

print("Petersen control (1,2,3 cop horizons):", [attractor(N, t) for t in (1, 2, 3)], flush=True)
P = [[idx[tuple(sorted((p[x], p[y])))] for x, y in V] for p in permutations(range(5))]
orb = {}
seen = set()
for s in range(1, U):
    if s not in seen:
        orbit = {sum(1 << p[i] for i in bits(s)) for p in P}
        orb[s] = len(orbit)
        seen.update(orbit)

binary = {s: tuple(2 if s & (1 << i) else 4 for i in range(10)) for s in orb}
stats, weights, horizons, example = Counter(), Counter(), Counter(), {}
for s in orb:
    for t in orb:
        if t < s:
            continue
        g = joined(binary[s], binary[t])
        k = 6 if not haspath(g, 6) else (7 if not haspath(g, 7) else 8)
        c, d = copnum(g)
        stats[k, c] += 1
        weights[k, c] += (1 + (s != t))*orb[s]*orb[t]
        horizons[k, c, d] += 1
        example.setdefault((k, c), (s, t, d))
assert sum(weights.values()) == 1022**2
print("k codes: 6=P6-free; 7=P7-free only; 8=contains P7. c=4 would mean >=4.")
print("orbit pairs by (k,c):", sorted(stats.items()))
print("ordered labelled counts:", sorted(weights.items()))
print("optimal cop-turn horizons by (k,c,d), orbit counts:", sorted(horizons.items()))
print("example binary support masks and horizons:", sorted(example.items()))

cases = {
    "both full": ((7,)*10, (7,)*10),
    "both sparse double port": ((6,) + (1,)*9, (6,) + (1,)*9),
    "one full, one sparse double port": ((7,)*10, (6,) + (1,)*9),
    "both binary, extra zero at bag zero": (tuple([3]+[4]*9), tuple([3]+[4]*9)),
}
for name, (a, b) in cases.items():
    g = joined(a, b)
    print(name, "n, P6, P7, (c,d):", len(g), haspath(g, 6), haspath(g, 7), copnum(g))
```
