```python
from itertools import combinations
from math import comb
import numpy as np

n = 27
blocks = np.ones((20, 6), dtype=np.int8)
for r, zeros in enumerate(combinations(range(6), 3)):
    blocks[r, list(zeros)] = 0

def make_words(ids):
    w = np.full((len(ids), n), 8, dtype=np.int8)
    for b in range(4):
        choice = (ids // 20**(3-b)) % 20
        w[:, 6*b:6*b+6] = 2*b + blocks[choice]
    return w

D = np.arange(n)[:, None]
P = np.arange(n)[None, :]
end = (P + D) % n
start = (P - D) % n
inside_cut0 = P + D < n

def all_cuts(words):
    w = np.ascontiguousarray(words.T)
    diff = np.abs(w[end] - w[None, :, :])
    blue_left = (diff <= 1) | (diff == 8)
    blue_left[0] = False
    blue_right = blue_left[D, start]

    # gap d in [1,26] represents [i,i+d] in the periodic doubled word.
    # Start with 2-paths indexed by (gap, right endpoint).
    dp = blue_right.astype(np.int32)
    prefix = np.empty_like(dp[:-1])
    for t in range(3, 8):
        np.cumsum(dp[:-1], axis=0, dtype=np.int32, out=prefix)
        if t % 2:
            # Standard: discard the leftmost vertex, keeping the right endpoint.
            dp[1:] = blue_left[1:] * prefix[D[1:]-1, end[1:]]
        else:
            # Reflected intermediate state: discard the rightmost vertex.
            dp[1:] = blue_right[1:] * prefix[D[1:]-1, start[1:]]

    # dp now counts only standard AP7, indexed by (gap, left endpoint).
    counts = np.empty((n, len(words)), dtype=np.int32)
    counts[0] = dp[inside_cut0].sum(axis=0, dtype=np.int32)
    leaving = dp.sum(axis=0, dtype=np.int32)
    entering = dp[D, start].sum(axis=0, dtype=np.int32)
    counts[1:] = counts[0] + np.cumsum((entering-leaving)[:-1], axis=0,
                                         dtype=np.int32)
    assert np.all(counts >= 0)
    return counts

def direct(word):
    w = list(map(int, word))
    B = [[(x-y) % 9 in (0, 1, 8) for y in w] for x in w]
    red = sum(not (B[a][b] or B[b][c] or B[c][d] or B[d][e] or B[e][a])
              for a,b,c,d,e in combinations(range(n), 5))
    blue = 0
    first = None
    for a,b,c,d,e,f,g in combinations(range(n), 7):
        if B[a][g] and B[g][b] and B[b][f] and B[f][c] and B[c][e] and B[e][d]:
            blue += 1
            if first is None:
                first = tuple(v+1 for v in (a,g,b,f,c,e,d))
    return red, blue, first

best = comb(n, 7) + 1
cut_min = np.full(n, best, dtype=np.int32)
hist = np.zeros(best+1, dtype=np.int64)
word_hist = np.zeros_like(hist)
for off in range(0, 20**4, 400):
    words = make_words(np.arange(off, off+400))
    counts = all_cuts(words)
    if off == 0:
        print("unswapped counts, cuts 0..26:", counts[:, 0].tolist())
        for s, j in [(0, 0), (1, 0), (13, 147), (26, 399)]:
            assert direct(np.roll(words[j], -s))[:2] == (0, int(counts[s,j]))
    vals, freq = np.unique(counts, return_counts=True)
    hist[vals] += freq
    vals, freq = np.unique(counts.min(axis=0), return_counts=True)
    word_hist[vals] += freq
    cut_min = np.minimum(cut_min, counts.min(axis=1))
    low = int(counts.min())
    if low < best:
        best = low
        s, j = map(int, np.unravel_index(counts.argmin(), counts.shape))
        raw = words[j].copy()
        cut = s

assert hist.sum() == 4_320_000 and word_hist.sum() == 160_000
witness = np.roll(raw, -cut)
red, blue, first = direct(witness)
assert (red, blue) == (0, best)
print("word-cut pairs:", int(hist.sum()), "words:", int(word_hist.sum()))
print("minimum:", best, "attaining pairs:", int(hist[best]),
      "attaining words:", int(word_hist[best]), "maximum:", int(np.flatnonzero(hist)[-1]))
print("minimum at each cut 0..26:", cut_min.tolist())
print("lowest five (count, frequency):",
      [(int(v), int(hist[v])) for v in np.flatnonzero(hist)[:5]])
print("raw word:", ''.join(map(str, raw)), "zero-based cut:", cut)
print("cut word:", ''.join(map(str, witness)))
print("direct red MC5:", red, "of", comb(n,5),
      "; direct standard blue AP7:", blue, "of", comb(n,7))
print("first blue traversal (one-based):", first)
```
