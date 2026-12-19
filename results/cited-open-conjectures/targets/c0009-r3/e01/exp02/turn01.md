```python
from itertools import permutations, combinations
import numpy as np

# Fix the first label at 0 by rotation; then quotient by label negation.
orders = np.array([(0,) + p for p in permutations(range(1, 8))
                   if p < tuple(-x % 8 for x in p)], dtype=np.int16)
assert orders.shape == (2520, 8)
red = np.array([1, 0, 1, 1, 0, 1, 1, 0], dtype=np.uint8)

def scores(words):
    # words[position, instance]. L(i,j) starts at i in [i,j];
    # H(i,j) starts at j. Either skip the opposite endpoint, or use
    # the red edge ij and switch orientation on the smaller interval.
    n, batch = words.shape
    L = np.ones((n, batch), dtype=np.uint8)
    H = L.copy()
    best = L[0].copy()
    for d in range(1, n):
        edge = red[words[:-d] - words[d:]]
        l, h = L[:-1], H[1:]
        L, H = np.maximum(l, edge * (1 + h)), np.maximum(h, edge * (1 + l))
        # Every L(i,j) is bounded by L(i,n-1), every H(i,j) by H(0,j).
        best = np.maximum(best, np.maximum(L[-1], H[0]))
    return best

def direct(word, k):
    n = len(word)
    r = [[(x-y) % 8 not in (1, 4, 7) for y in word] for x in word]
    ranks = tuple(t//2 if t % 2 == 0 else k-1-t//2 for t in range(k))
    counts, witnesses = [], []
    for order in (ranks, tuple(k-1-x for x in ranks)):
        edges = tuple(zip(order, order[1:]))
        count, witness = 0, None
        for s in combinations(range(n), k):
            if all(r[s[i]][s[j]] for i, j in edges):
                count += 1
                if witness is None:
                    witness = tuple(s[i] for i in order)
        counts.append(count)
        witnesses.append(witness)
    return counts, witnesses

def histogram(h):
    return {i: int(v) for i, v in enumerate(h) if v}

print("Unweighted template score histogram:",
      histogram(np.bincount(scores(orders.T.copy()))), flush=True)

for a, n in [(9, 20), (10, 22)]:
    hist = np.zeros(n+1, dtype=np.int64)
    consecutive_hist = hist.copy()
    best, word = n+1, None
    consecutive_masks = {sum(1 << ((i+t) % 8) for t in range(4)) for i in range(8)}
    for heavy in combinations(range(8), n-16):
        weights = np.full(8, 2)
        weights[list(heavy)] = 3
        W = np.ascontiguousarray(orders[:, np.repeat(np.arange(8), weights)].T)
        sc = scores(W)
        hist += np.bincount(sc, minlength=n+1)
        if n == 20:
            masks = (1 << orders[:, heavy]).sum(axis=1)
            consecutive_hist += np.bincount(sc[np.isin(masks, list(consecutive_masks))],
                                            minlength=n+1)
        j = int(sc.argmin())
        if int(sc[j]) < best:
            best, word = int(sc[j]), tuple(map(int, W[:, j]))
    print("a,n =", (a, n), "representatives =", int(hist.sum()),
          "score histogram =", histogram(hist), flush=True)
    if n == 20:
        print("Four consecutive heavy labels:", histogram(consecutive_hist), flush=True)
    print("Best score =", best, "word =", ''.join(map(str, word)),
          "one-away parents (score a) =", int(hist[a]), flush=True)
    triangles = sum(all((word[i]-word[j]) % 8 in (1,4,7) for i,j in combinations(s,2))
                    for s in combinations(range(n), 3))
    print("Direct blue triangle count:", triangles, flush=True)
    for k in sorted({a, best, best+1}):
        if k <= n:
            counts, witnesses = direct(word, k)
            print("Direct k =", k, "red counts [min-first,max-first] =", counts,
                  "first paths =", witnesses, flush=True)
            assert bool(sum(counts)) == (k <= best)
```
