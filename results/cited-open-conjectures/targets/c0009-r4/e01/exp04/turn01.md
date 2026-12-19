```python
from itertools import permutations, combinations_with_replacement, combinations
from collections import Counter
import numpy as np

rng = np.random.default_rng(4701)
labels = np.arange(8, dtype=np.uint8)
red = ~np.isin((labels[:, None].astype(int) - labels) % 8, [1, 4, 7])

def scores(words):
    w = np.asarray(words, dtype=np.uint8)
    k, n = w.shape
    L = np.ones_like(w)
    R = L.copy()
    best = np.ones(k, dtype=np.uint8)
    for d in range(1, n):
        # L anchored at the left endpoint, R at the right endpoint.
        # Either skip the opposite endpoint, or take it and switch anchors.
        edge = red[w[:, :-d], w[:, d:]]
        a, b = L[:, :-1], R[:, 1:]
        L = np.maximum(a, (b + 1) * edge)
        R = np.maximum(b, (a + 1) * edge)
        best = np.maximum(best, np.maximum(L[:, -1], R[:, 0]))
    return best

def direct(w):
    for k in range(len(w), 0, -1):
        for c in combinations(range(len(w)), k):
            for v in (c, c[::-1]):
                p = [v[i//2] if i % 2 == 0 else v[-1-i//2] for i in range(k)]
                if all(red[w[i], w[j]] for i, j in zip(p, p[1:])):
                    return k

small = rng.integers(8, size=(35, 10), dtype=np.uint8)
assert list(scores(small)) == [direct(w) for w in small]

def text(w):
    return ''.join(map(str, w.tolist()))

perms = np.array([(0,) + p for p in permutations(range(1, 8))
                  if p < tuple((-i) % 8 for i in p)], dtype=np.uint8)
assert len(perms) == 2520
fold = np.concatenate((perms, (perms[:, ::-1] + 4) % 8), axis=1)
assert all(not (not red[i,j] and not red[i,k] and not red[j,k])
           for i,j,k in combinations(range(8), 3))

# A sampled upper bound on the minimum for the exhaustive folded search.
ids = np.arange(16)
layouts = np.array([np.repeat(ids, 1 + np.bincount(c, minlength=16))
                    for c in combinations_with_replacement(range(16), 4)])
best, witness = 21, None
for _ in range(12):
    w = fold[rng.integers(len(fold), size=(2048, 1)),
             layouts[rng.integers(len(layouts), size=2048)]]
    s = scores(w)
    if s.min() < best:
        best, witness = int(s.min()), w[s.argmin()].copy()
print("fold20 sampled upper", best, text(witness), flush=True)

def improve(cap):
    s = scores(fold)
    words = fold[s <= cap]
    last = np.zeros(len(words), dtype=np.int8)
    counts = [len(words)]
    for depth in range(4):
        ww, ll = [], []
        for j in range(16):
            ix = np.flatnonzero(last <= j)
            for start in range(0, len(ix), 2048):
                x = words[ix[start:start+2048]]
                pos = j + depth
                y = np.concatenate((x[:, :pos+1], x[:, pos:]), axis=1)
                s = scores(y)
                keep = s <= cap
                if keep.any():
                    if depth == 3:
                        i = s.argmin()
                        return int(s[i]), y[i].copy(), counts
                    ww.append(y[keep])
                    ll.append(np.full(keep.sum(), j, dtype=np.int8))
        counts.append(sum(map(len, ww)))
        if not ww:
            break
        words, last = np.concatenate(ww), np.concatenate(ll)
    return None, None, counts

while best > 8:
    z, v, counts = improve(best - 1)
    print("fold20 cap", best-1, "surviving prefixes by extra width", counts,
          "improvement", z, flush=True)
    if z is None:
        break
    best, witness = z, v
print("fold20 result", best, text(witness), "family size", len(fold)*len(layouts),
      flush=True)

# Every allowed h=1 periodic seed is a permutation with blue mirror pairs.
seeds = perms[(~red[perms[:, :4], perms[:, ::-1][:, :4]]).all(axis=1)]
for t in (1, 2, 3):
    s = scores(np.tile(seeds, (1, 5*t)))
    print("periodic h=1 t=", t, "histogram", sorted(Counter(map(int,s)).items()),
          "best seed", text(seeds[s.argmin()]), "target", 16*t, flush=True)

# Two independent run orders, with each label split as 1+3, 2+2, or 3+1.
best32, v32, hist = 33, None, Counter()
for block in range(64):
    m = 1024
    first = np.argsort(rng.random((m, 8)), axis=1)
    second = np.argsort(rng.random((m, 8)), axis=1)
    order = np.concatenate((first, second), axis=1)
    widths = rng.integers(1, 4, size=(m, 8))
    if block % 4 == 0:
        widths[:] = 2
    widths = np.concatenate((np.take_along_axis(widths, first, axis=1),
                             4 - np.take_along_axis(widths, second, axis=1)), axis=1)
    keep = order[:, 7] != order[:, 8]
    w = np.repeat(order[keep].ravel(), widths[keep].ravel()).reshape(-1,32)
    s = scores(w)
    hist.update(map(int, s))
    if s.min() < best32:
        best32, v32 = int(s.min()), w[s.argmin()].copy()
print("two-run32 sampled", sum(hist.values()), "histogram", sorted(hist.items()),
      "best", best32, text(v32), flush=True)
```
