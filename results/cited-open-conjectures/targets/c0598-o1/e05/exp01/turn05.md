```python
from collections import Counter
from itertools import permutations, combinations, combinations_with_replacement
import numpy as np

def compose(p, q):
    return tuple(p[i] for i in q)

def inverse(p):
    return tuple(p.index(i) for i in range(5))

P = list(permutations(range(5)))
G = [p for p in P if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
idx = {p: i for i, p in enumerate(G)}
pairs = sorted({tuple(sorted({i, idx[inverse(G[i])] })) for i in range(1, 60)},
               key=lambda z: (len(z), z))
bit = {v: j for j, z in enumerate(pairs) for v in z}
aut = [[bit[idx[compose(compose(p, G[z[0]]), inverse(p))]] for z in pairs] for p in P]
def image(m, a):
    return sum(1 << a[j] for j in range(37) if m >> j & 1)

masks = [0x28b4001b6, 0x68b4001b6, 0x28b4001b7, 0x68b4001b7,
         0x28b4005b7, 0x68b4005b7, 0x1ad15a8775, 0x1ad15a877d,
         0x9c06016d7, 0x1a4b9e1dab, 0x1b51b48bfe, 0x1a4b9e1deb]
T = np.array(list(combinations_with_replacement(range(60), 3))).T
triples = tuple(T)
full = (1 << 60) - 1
V = set(range(60))

def audit(m):
    S = {v for j, pair in enumerate(pairs) if m >> j & 1 for v in pair}
    # Rebuild edges from u^{-1}v in S, independently of the search's row tables.
    A = [{v for v in V if idx[compose(inverse(u), G[v])] in S} for u in G]
    N = [ns | {v} for v, ns in enumerate(A)]
    assert all(v not in A[v] and all(v in A[w] for w in A[v]) for v in V)
    seen = {0}
    while True:
        grow = seen.union(*(A[v] for v in seen))
        if grow == seen:
            break
        seen = grow
    assert seen == V

    counts = [0] * 6
    def extend(path):
        counts[len(path)-1] += 1
        if len(path) < 6:
            for w in A[path[-1]].difference(path):
                if all(w not in A[v] for v in path[:-1]):
                    extend(path + (w,))
    extend((0,))
    assert counts[5] == 0

    # Full labeled cop array: no translation quotient and no cop-move restriction.
    n = np.array([sum(1 << w for w in ns) for ns in N], dtype=np.uint64)
    s = np.uint64(full) ^ (n[:,None,None] | n[None,:,None] | n[None,None,:])
    lut = np.zeros((8, 256), dtype=np.uint64)
    for k in range(8):
        for x in range(1, 256):
            i = 8*k + (x & -x).bit_length()-1
            lut[k,x] = lut[k,x & (x-1)] | (n[i] if i < 60 else np.uint64(0))
    hist = []
    first_empty = None
    while True:
        masks_at_triples = s[triples].tolist()
        hist.append((sum(x.bit_count() for x in masks_at_triples),
                     sum(bool(x) for x in masks_at_triples)))
        if first_empty is None and 0 in masks_at_triples:
            first_empty = (len(hist)-1, tuple(map(int,T[:,masks_at_triples.index(0)])))
        can_reply = np.zeros_like(s)
        for k in range(8):
            can_reply |= lut[k, ((s >> (8*k)) & 255).astype(np.uint8)]
        for axis in range(3):
            src = np.moveaxis(can_reply, axis, 0)
            dst = np.empty_like(src)
            for i, choices in enumerate(N):
                dst[i] = np.bitwise_and.reduce(src[list(choices)], axis=0)
            can_reply = np.moveaxis(dst, 0, axis)
        nxt = s & can_reply
        if np.array_equal(nxt, s):
            break
        s = nxt
    assert hist[0][1] == 37820 and hist[-1] == (0,0)
    return len(S), counts, hist, first_empty

seen = set()
degree_counts = Counter()
for m in masks:
    orbit = {image(m, a) for a in aut}
    assert not (orbit & seen)
    seen.update(orbit)
    degree, counts, hist, empty = audit(m)
    degree_counts[degree] += len(orbit)
    print(hex(m), "labeled sets", len(orbit), "degree", degree, "rooted P5,P6", counts[-2:],
          "safe states/nonempty cop multisets", hist, "first empty (round,triple)", empty, flush=True)
h = aut[P.index((1,2,0,3,4))]
print("total", len(seen), "degree frequencies", sorted(degree_counts.items()),
      "fixed by (123)", sum(image(m,h) == m for m in seen))
```
