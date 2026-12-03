```python
from collections import Counter
from itertools import product
import numpy as np

def orbit(k):
    return {t[i:] + t[:i] for t in (k, k[::-1]) for i in range(4)}

shapes = {k for k in product(range(8), repeat=4) if sum(k) == 8}
reps = sorted({min(orbit(k)) for k in shapes})
words = [w for w in product(range(4), repeat=4)
         if w[0] == 0 and all(w[i] <= 1 + max(w[:i]) for i in range(1, 4))
         and len(set(w)) < 4]
assert len(words) == 14
palette = np.arange(65536, dtype=np.uint32)
outer = [((palette >> (2*j)) & 3).astype(np.uint8) for j in range(8)]
pc = np.array([m.bit_count() for m in range(16)], dtype=np.uint8)
down = [sum(1 << b for b in range(256) if b & ~m == 0) for m in range(256)]

hist = Counter()
best = 15
example = None
for k in reps:
    faces = []
    s = 0
    for i, advance in enumerate(k):
        for _ in range(advance):
            faces.append((i, 4+s%8, 4+(s+1)%8))
            s += 1
        faces.append((i, (i+1)%4, 4+s%8))
    assert s == 8 and len(set(faces)) == 12
    N = [set() for _ in range(12)]
    incident = []
    for f in faces:
        for v in f:
            N[v].update(u for u in f if u != v)
        incident.append(sum(1 << (v-4) for v in f if v >= 4))
    cover = [0]*4096
    for m in range(1, 4096):
        lb = m & -m
        cover[m] = cover[m ^ lb] | incident[lb.bit_length()-1]

    langs = [0]*4096
    for wi, w in enumerate(words):
        c = list(map(np.uint8, w)) + outer
        bits = [np.left_shift(np.uint8(1), col) for col in c]
        R = np.zeros(65536, dtype=np.uint32)
        B = np.zeros_like(R)
        for j, (u,v,z) in enumerate(faces):
            rainbow = (c[u] != c[v]) & (c[v] != c[z]) & (c[z] != c[u])
            R |= np.asarray(rainbow, dtype=np.uint32) << j
        for v in range(4,12):
            seen = np.zeros(65536, dtype=np.uint8)
            for u in N[v]:
                seen |= bits[u]
            B |= (pc[seen] < min(3,len(N[v]))).astype(np.uint32) << (v-4)
        # table[M] has bit b iff some coloring has deficiency set b
        # and every marked face in M is rainbow.
        table = [0]*4096
        for key in np.unique((R << 8) | B).tolist():
            table[key >> 8] |= 1 << (key & 255)
        for j in range(12):
            d = 1 << j
            for start in range(0,4096,2*d):
                for m in range(start,start+d):
                    table[m] |= table[m+d]
        for m, t in enumerate(table):
            if t & down[cover[m]]:
                langs[m] |= 1 << wi
    weight = len(orbit(k))
    for m, lang in enumerate(langs):
        n = lang.bit_count()
        hist[n] += weight
        if n < best:
            best = n
            example = (k, m, [faces[j] for j in range(12) if m >> j & 1],
                       [''.join(map(str,w)) for i,w in enumerate(words) if lang >> i & 1])

assert sum(hist.values()) == len(shapes)*4096
print("shapes, dihedral representatives, labeled shape-marking pairs:",
      len(shapes), len(reps), sum(hist.values()))
print("attainable nonrainbow pattern count -> number of collars:", sorted(hist.items()))
print("minimum; witness (advances, mark mask, marked faces, exact nonrainbow language):",
      best, example)
```
