```python
from collections import Counter
import numpy as np

def parents():
    rows = [0x149f << j for j in range(11)]
    return [
        ("G23", 23, 7, rows),
        ("P22", 22, 6, [r & ((1 << 22) - 1) for r in rows]),
        ("R22", 22, 7, rows[:10] + [0x63a]),
    ]

def weight_masks(n, rows):
    # Bit w of W[f]: a length-n word of weight w restricts to f on the row basis.
    m = 1 << len(rows)
    idx = np.arange(m)
    W = np.zeros(m, dtype=np.uint32)
    W[0] = 1
    for j in range(n):
        col = sum(((r >> j) & 1) << h for h, r in enumerate(rows))
        W = W | (W[idx ^ col] << 1)
    assert np.all(W)
    return W

def weights(mask):
    return tuple(i for i in range(int(mask).bit_length()) if (int(mask) >> i) & 1)

for name, n, d, rows in parents():
    W = weight_masks(n, rows)
    m = len(W)
    idx = np.arange(m)
    print(name, "parent dual weights", weights(W[0]), "coset weight-set types", len(set(W)))
    shifted = W << 1
    M1 = W[0] | shifted
    one = [f for f, z in enumerate(M1) if d <= int(z).bit_count()-1 <= d+1]
    print(" t=1: tested", m, "passed", len(one),
          "by spectrum", dict(Counter(weights(M1[f]) for f in one)))
    # Appended coordinates are unordered. Include zero and diagonal pairs.
    # Cache popcounts by 16-bit half; all masks fit in 32 bits.
    pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
    hist = Counter()
    types = Counter()
    examples = []
    for f in range(m):
        g = idx[f:]
        z = M1[f] | shifted[g] | (W[f ^ g] << 2)
        s = pc[z & 65535] + pc[z >> 16] - 1
        hist.update({i:int(c) for i,c in enumerate(np.bincount(s)) if c})
        keep = (s >= d) & (s <= d+2)
        vals, counts = np.unique(z[keep], return_counts=True)
        for v, c in zip(vals, counts):
            types[int(v)] += int(c)
        if keep.any() and len(examples) < 6:
            examples.extend((f,int(h)) for h in g[keep][:6-len(examples)])
    print(" t=2: tested", sum(hist.values()), "histogram (#positive weights:count)", dict(sorted(hist.items())))
    print(" passed", sum(types.values()), "by spectrum", {weights(v):c for v,c in types.items()},
          "example row-basis functionals", examples)
```

