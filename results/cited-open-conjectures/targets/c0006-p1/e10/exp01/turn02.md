```python
from itertools import combinations, groupby
from collections import Counter
from functools import lru_cache
import base64, zlib
import numpy as np

seed = "576766788800011122233344545"
blocks = []
for b in range(4):
    w = np.full((20, 6), 2*b + 1, dtype=np.uint8)
    for i, places in enumerate(combinations(range(6), 3)):
        w[i, list(places)] = 2*b
    blocks.append(w)
blocks.append(np.full((1, 3), 8, dtype=np.uint8))
cases = np.zeros((20**4, 5), dtype=np.uint8)
cases[:, :4] = np.indices((20,)*4, dtype=np.uint8).reshape(4, -1).T
d = np.arange(9)
blue = np.isin((d[:, None] - d) % 9, [0, 1, 8])

def ap7(words):
    B = np.triu(blue[words[:, :, None], words[:, None, :]], k=1)
    prev = B
    for t in range(3, 8):
        cur = np.zeros(B.shape, dtype=np.int32)
        if t % 2:
            cur[:, :-1, :] = np.cumsum(prev[:, :0:-1, :], axis=1,
                                        dtype=np.int32)[:, ::-1, :]
        else:
            cur[:, :, 1:] = np.cumsum(prev[:, :, :-1], axis=2, dtype=np.int32)
        cur *= B
        prev = cur
    return prev.sum(axis=(1, 2))

def segment(desc):
    b, start, stop = desc
    return blocks[b][:, start:stop]

@lru_cache(None)
def pair_counts(s, t):
    x, y = segment(s), segment(t)
    m, n = len(x), len(y)
    words = np.concatenate((np.repeat(x, n, axis=0), np.tile(y, (m, 1))), axis=1)
    return ap7(words).reshape(m, n)

I, J = np.triu_indices(27, k=1)
def mask(word):
    x = np.fromiter(map(int, word), dtype=np.uint8)
    bits = np.packbits(~blue[x[I], x[J]], bitorder="little")
    return int.from_bytes(bits.tobytes(), "little")

assert ap7(np.array([list(map(int, seed))], dtype=np.uint8)).item() == 4
hits = Counter()
by_mask = {}
screened_in = 0
for cut in range(27):
    order = [(cut + i) % 27 for i in range(27)]
    parts = []
    for b, group in groupby(order, key=lambda x: x // 6):
        group = list(group)
        parts.append((b, group[0] % 6, group[-1] % 6 + 1))

    # Every segment has at most six vertices, so different segment pairs
    # count disjoint sets of seven-subsets, even when the cut splits a block.
    bound = np.zeros(len(cases), dtype=np.int32)
    for s, t in combinations(parts, 2):
        if s[2]-s[1] + t[2]-t[1] >= 7:
            bound += pair_counts(s, t)[cases[:, s[0]], cases[:, t[0]]].astype(np.int32)
    keep = np.flatnonzero(bound <= 4)
    screened_in += len(keep)
    for start in range(0, len(keep), 512):
        q = cases[keep[start:start+512]]
        words = np.concatenate([segment(s)[q[:, s[0]]] for s in parts], axis=1)
        counts = ap7(words)
        for j in np.flatnonzero(counts <= 4):
            w = "".join(map(str, words[j].tolist()))
            count = int(counts[j])
            hits[count] += 1
            by_mask.setdefault(mask(w), (count, w))

print("word-cut pairs:", 27 * len(cases), "passed segment-pair bound:", screened_in)
print("exact AP7 counts <=4, with multiplicity:", sorted(hits.items()))
print("distinct ordered red masks by AP7 count:", sorted(Counter(n for n, w in by_mask.values()).items()))
assert mask(seed) in by_mask
for m, (n, w) in by_mask.items():
    if n == 0:
        red = lambda i, j: bool((m >> (i*(53-i)//2 + j-i-1)) & 1)
        rc = sum(red(a,b) and red(b,c) and red(c,d) and red(d,e) and red(a,e)
                 for a,b,c,d,e in combinations(range(27), 5))
        bp = sum(not (red(a,g) or red(b,g) or red(b,f) or red(c,f) or red(c,e) or red(d,e))
                 for a,b,c,d,e,f,g in combinations(range(27), 7))
        print("zero-path candidate:", w, hex(m), "independent MC5/80730, AP7/888030:", rc, bp)

words = [seed] + sorted(w for m, (n, w) in by_mask.items() if n == 4 and m != mask(seed))
print("repair seeds, newline-separated decimal words, zlib+base64:")
print(base64.b64encode(zlib.compress("\n".join(words).encode(), 9)).decode())
```
