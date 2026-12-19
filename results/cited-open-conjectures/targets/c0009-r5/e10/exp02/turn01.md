```python
from itertools import permutations, combinations, islice
from math import comb
import numpy as np

# Types 0..4 = x_i, 5..9 = y_i, 10 = z.
red = np.ones((11, 11), dtype=bool)
for i in range(5):
    for j in ((i-1) % 5, (i+1) % 5):
        red[i, j] = red[j, i] = False
        red[5+i, j] = red[j, 5+i] = False
    red[10, 5+i] = red[5+i, 10] = False

gaps = list(combinations(range(22), 2))
take = np.empty((len(gaps), 22), dtype=np.intp)
for h, (s, t) in enumerate(gaps):
    it = iter(range(20))
    take[h] = [20 if j in (s, t) else next(it) for j in range(22)]

def longest(words):
    w = np.ascontiguousarray(words.T)
    right = np.ones_like(w)
    left = np.ones_like(w)
    for d in range(1, 22):
        # Before span d, each entry is the best path starting at that
        # rank in that direction with first span < d (singleton allowed).
        r, l = right[:-d], left[d:]
        ok = red[w[:-d], w[d:]]
        new_r = (l + 1) * ok
        new_l = (r + 1) * ok
        np.maximum(r, new_r, out=r)
        np.maximum(l, new_l, out=l)
    return right.max(axis=0), left.max(axis=0)

perms = list(permutations(range(5)))
orders = [p for p in perms if p[0] == 0 and p[1] in (1, 2)]
assert len(orders) == 12
hist = np.zeros((4, 23), dtype=np.int64)
best = 23
for p in orders:
    for slot in range(4):
        for start in range(0, 120, 20):
            sigmas = perms[start:start+20]
            base = np.array([
                [5+sigma[i] if j == slot else i for i in p for j in range(4)] + [10]
                for sigma in sigmas
            ], dtype=np.uint8)
            words = base[:, take].reshape(-1, 22)
            f, r = longest(words)
            lengths = np.maximum(f, r)
            hist[slot] += np.bincount(lengths, minlength=23)
            k = int(lengths.argmin())
            if int(lengths[k]) < best:
                best = int(lengths[k])
                word = list(map(int, words[k]))
                h, g = divmod(k, len(gaps))
                params = (p, sigmas[h], slot, gaps[g])
                directional = (int(f[k]), int(r[k]))

assert hist.sum() == 1330560
assert np.array_equal(hist, hist[::-1])
print("Histograms {longest red order: frequency} by shadow slot (zero-based):")
for slot, row in enumerate(hist):
    print(slot, {k: int(n) for k, n in enumerate(row) if n})
print("minimum:", best, "forward/reflected maxima:", directional)
print("packet order, sigma indexed by i, slot, final apex ranks:", params)
print("attaining word:", word, flush=True)

# Independent check on the attaining word using the paper's rank permutations.
def blue(a, b):
    a, b = sorted((a, b))
    if b == 10:
        return 5 <= a < 10
    return a < 5 and (b-a) % 5 in (1, 4)

B = np.array([[blue(a, b) for b in word] for a in word])
edges = sum(bool(B[i, j]) for i, j in combinations(range(22), 2))
triangles = sum(bool(B[i, j] and B[j, k] and B[i, k])
                for i, j, k in combinations(range(22), 3))
print("blue edges:", edges, "blue triangles:", triangles, "triples:", comb(22, 3))
assert triangles == 0

def direct(m):
    p = np.array([j//2 if j % 2 == 0 else m-1-j//2 for j in range(m)])
    counts = [0, 0]
    examples = [None, None]
    subsets = combinations(range(22), m)
    checked = 0
    while batch := list(islice(subsets, 8192)):
        s = np.array(batch, dtype=np.uint8)
        checked += len(s)
        for h, q in enumerate((p, m-1-p)):
            ok = ~B[s[:, q[:-1]], s[:, q[1:]]].any(axis=1)
            counts[h] += int(ok.sum())
            if examples[h] is None and ok.any():
                examples[h] = s[int(ok.argmax()), q].tolist()
    assert checked == comb(22, m)
    print("order:", m, "subsets:", checked, "red counts (forward, reflected):",
          counts, "example paths in traversal order:", examples)
    return counts

for m in sorted({10, best, best+1}):
    counts = direct(m)
    assert (sum(counts) != 0) == (m <= best)
```
