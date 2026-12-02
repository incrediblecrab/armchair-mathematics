```python
import itertools as it
from collections import Counter
import numpy as np

def blue(x, y):
    return (x - y) % 8 in (1, 4, 7)

triangles = [q for q in it.combinations(range(8), 3)
             if all(blue(x, y) for x, y in it.combinations(q, 2))]
print("Wagner blue label triangles:", triangles)
assert not triangles
red = np.array([[not blue(x, y) for y in range(8)] for x in range(8)])

def lengths(w):
    # L[i,j]: longest direct path starting at i within [i,j].
    # R[i,j]: longest reflected path starting at j within [i,j].
    L = np.ones(w.shape, dtype=np.uint8)
    R = L.copy()
    direct, reflected = L[:, -1].copy(), R[:, 0].copy()
    for gap in range(1, w.shape[1]):
        e = red[w[:, :-gap], w[:, gap:]]
        l, r = L[:, :-1], R[:, 1:]
        L, R = np.maximum(l, e * (1+r)), np.maximum(r, e * (1+l))
        direct = np.maximum(direct, L[:, -1])
        reflected = np.maximum(reflected, R[:, 0])
    return direct, reflected

def brute(word):
    best = [1, 1]
    for k in range(2, len(word)+1):
        p = [i//2 if i%2 == 0 else k-1-i//2 for i in range(k)]
        for s in it.combinations(word, k):
            for h, ranks in enumerate((p, [k-1-i for i in p])):
                if all(not blue(s[i], s[j]) for i, j in zip(ranks, ranks[1:])):
                    best[h] = k
    return tuple(best)

rng = np.random.default_rng(4708)
small = rng.integers(0, 8, (16, 10), dtype=np.uint8)
assert list(zip(*lengths(small))) == [brute(tuple(map(int, w))) for w in small]

for totals, a in [([2,3]*4, 9), ([4]*8, 14)]:
    weights = np.array(totals)
    N = sum(totals)
    assert N == 5*(a-1)//2
    reps = [0, 1] if N == 20 else [0]
    for split in (False, True):
        hist = Counter()
        best = None
        def check(w):
            global best
            d, r = lengths(w)
            m = np.maximum(d, r)
            hist.update({k: int(v) for k,v in enumerate(np.bincount(m)) if v})
            j = int(m.argmin())
            if best is None or m[j] < best[0]:
                best = (int(m[j]), int(d[j]), int(r[j]), w[j].tolist())
            if m[j] < a:
                print("COUNTEREXAMPLE", "a,b,N =", (a,3,N),
                      "max/direct/reflected/expanded_word =", best, flush=True)
                raise SystemExit
        for x in reps:
            # Rotations preserving totals normalize the first (or split) label.
            # Label reflection about x orders its two cyclic neighbors.
            p = np.array([s for s in it.permutations(y for y in range(8) if y != x)
                          if s.index((x+1)%8) < s.index((x-1)%8)], dtype=np.uint8)
            if not split:
                z = np.column_stack((np.full(len(p), x, dtype=np.uint8), p))
                check(np.repeat(z.ravel(), weights[z].ravel()).reshape(-1,N))
            else:
                for i,j in it.combinations(range(9),2):
                    if j == i+1:
                        continue
                    z = np.full((len(p),9), x, dtype=np.uint8)
                    z[:, [k for k in range(9) if k not in (i,j)]] = p
                    mult = weights[z]
                    for left in range(1,totals[x]):
                        mult[:,i], mult[:,j] = left, totals[x]-left
                        check(np.repeat(z.ravel(), mult.ravel()).reshape(-1,N))
        print("N,a =", (N,a), "split labels =", int(split),
              "symmetry representatives =", sum(hist.values()),
              "histogram of longest reflective path =", sorted(hist.items()),
              "best (max,direct,reflected,word) =", best, flush=True)
```
