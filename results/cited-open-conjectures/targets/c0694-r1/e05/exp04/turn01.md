```python
from itertools import permutations, combinations, islice
from random import Random
import numpy as np

def mul(a, b, mod):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a = (a << 1) ^ (mod if a & 8 else 0)
        b >>= 1
    return out

def contributions(mod):
    C = np.zeros((14, 14), dtype=np.uint16)
    for i in range(14):
        i2 = mul(i, i, mod)
        i3 = mul(i2, i, mod)
        for v in range(14):
            C[i, v] = mul(i, v, mod) | (mul(i2, v, mod) << 4) | (mul(i3, v, mod) << 8)
    return C

def inside_data(k):
    words = list(permutations(range(k)))
    rank = {w: i for i, w in enumerate(words)}
    moves = []
    for a, b, c, d in combinations(range(k), 4):
        for x, y, z in ((b,c,d), (c,b,d), (d,b,c)):
            g = list(range(k))
            g[a], g[x], g[y], g[z] = x, a, z, y
            moves.append(g)
    nbr = np.array([[rank[tuple(w[i] for i in g)] for g in moves] for w in words])
    return np.array(words, dtype=np.uint8), nbr

def scores(C, positions, symbols, words):
    return np.bitwise_xor.reduce(C[np.array(positions), np.array(symbols)[words]], axis=1)

inside = {k: inside_data(k) for k in (5, 6)}
outside = {k: np.array(list(islice(permutations(range(k)), 80640)), dtype=np.uint8)
           for k in (8, 9)}
U = tuple(range(14))

# A split is useful only after checking that its common outside assignments
# attain every checksum. Then each observed inside difference d witnesses a
# double-transposition conflict between s and s XOR d for EVERY base s.
for mod in (0x13, 0x19, 0x1f):
    C = contributions(mod)
    rng = Random(1600)
    covered = np.zeros(4096, dtype=bool)
    covered[0] = True
    first128 = None
    for k, limit in ((6, 192), (5, 512)):
        words, nbr = inside[k]
        tested = universal = contributing = 0
        for trial in range(1, limit + 1):
            if covered.all():
                break
            P = sorted(rng.sample(U, k))
            V = sorted(rng.sample(U, k))
            h = scores(C, P, V, words)
            ds = np.unique(h[:, None] ^ h[nbr])
            if covered[ds].all():
                continue
            tested += 1
            R = [i for i in U if i not in P]
            W = [v for v in U if v not in V]
            ext = scores(C, R, W, outside[14-k])
            if not np.all(np.bincount(ext, minlength=4096)):
                continue
            universal += 1
            covered[ds] = True
            contributing += 1
            if first128 is None and covered[:128].all():
                first128 = (k, trial)
            if covered.all():
                break
        print("mod", hex(mod), "inside", k, "last trial", trial, "tested", tested,
              "universal", universal, "contributing", contributing,
              "witnessed nonzero differences", int(covered.sum())-1,
              "first 128-clique", first128, flush=True)
        if covered.all():
            break
    print("missing (first 40)", np.flatnonzero(~covered)[:40].tolist(), flush=True)
```
