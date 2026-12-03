```python
from itertools import permutations, combinations, groupby
from math import comb
import numpy as np

orders = np.array([(0,) + p for p in permutations(range(1, 8))
                   if p < tuple(-x % 8 for x in p)], dtype=np.int8)
assert len(orders) == 2520
red = np.array([1, 0, 1, 1, 0, 1, 1, 0], dtype=np.uint8)

def scores(W):
    n, batch = W.shape
    L = np.ones((n, batch), dtype=np.uint8)
    H = L.copy()
    best = L[0].copy()
    for d in range(1, n):
        e = red[(W[:-d] - W[d:]) & 7]
        l, h = L[:-1], H[1:]
        L, H = np.maximum(l, e * (1 + h)), np.maximum(h, e * (1 + l))
        best = np.maximum(best, np.maximum(L[-1], H[0]))
    return best

def deletion_types(n):
    # A deletion leaves all eight blocks nonempty. Return the core weights
    # and precisely the blocks whose label could have been deleted.
    for h in combinations(range(8), n-17):
        yield tuple(2 + (i in h) for i in range(8)), [i for i in range(8) if i not in h]
    for h in combinations(range(8), n-16):
        for s in range(8):
            if s not in h:
                yield tuple(1 if i == s else 2 + (i in h) for i in range(8)), [s]

def direct(w, k):
    n = len(w)
    r = [[(x-y) % 8 not in (1, 4, 7) for y in w] for x in w]
    ranks = tuple(t//2 if t % 2 == 0 else k-1-t//2 for t in range(k))
    counts = []
    for p in (ranks, tuple(k-1-x for x in ranks)):
        edges = tuple(zip(p, p[1:]))
        counts.append(sum(all(r[s[i]][s[j]] for i, j in edges)
                          for s in combinations(range(n), k)))
    triangles = sum(not (r[i][j] or r[i][l] or r[j][l])
                    for i, j, l in combinations(range(n), 3))
    return counts, triangles

def hist(h):
    return {i: int(v) for i, v in enumerate(h) if v}

for a, n, seed in [(9, 20, "00022266633557774411"),
                   (10, 22, "0002226665554443377111")]:
    seed = tuple(map(int, seed))
    neighbors = set()
    for i, x in enumerate(seed):
        core = seed[:i] + seed[i+1:]
        for j in range(n):
            w = core[:j] + (x,) + core[j:]
            if sum(1 for _ in groupby(w)) > 8:
                neighbors.add(w)
    neighbors = sorted(neighbors)
    sc = scores(np.ascontiguousarray(np.array(neighbors, dtype=np.int8).T))
    j = int(sc.argmin())
    print("a,n", (a,n), "genuinely interleaved neighbors of first optimal parent:",
          hist(np.bincount(sc)), flush=True)
    best, witness = a+1, seed
    if int(sc[j]) <= best:
        best, witness = int(sc[j]), neighbors[j]

    core_hist = np.zeros(n+1, dtype=np.int64)
    insert_hist = np.zeros(n+1, dtype=np.int64)
    total_slots = 0
    for weights, sources in deletion_types(n):
        pos = np.repeat(np.arange(8), weights)
        assert len(pos) == n-1
        cores = np.ascontiguousarray(orders[:, pos].T)
        cs = scores(cores)
        core_hist += np.bincount(cs, minlength=n+1)
        total_slots += len(orders) * len(sources) * n
        # The core is an ordered induced subgraph of EVERY reinsertion.
        # A core score >= a+1 cannot improve the known contiguous minimum.
        eligible = np.flatnonzero(cs <= a)
        for start in range(0, len(eligible), 128):
            ids = eligible[start:start+128]
            C = cores[:, ids]
            for z in sources:
                label = orders[ids, z][None, :]
                words = np.ascontiguousarray(np.concatenate(
                    [np.concatenate((C[:j], label, C[j:]), axis=0) for j in range(n)],
                    axis=1))
                ss = scores(words)
                insert_hist += np.bincount(ss, minlength=n+1)
                j = int(ss.argmin())
                if int(ss[j]) < best:
                    best, witness = int(ss[j]), tuple(map(int, words[:, j]))

    assert total_slots == len(orders) * comb(8, n-16) * 8 * n
    print("distinct normalized deletion cores:", int(core_hist.sum()),
          "score histogram:", hist(core_hist), flush=True)
    print("parent/source-block/reinsertion-slot choices:", total_slots,
          "exactly scored after core filter:", int(insert_hist.sum()),
          "their histogram:", hist(insert_hist), flush=True)
    print("hit choices (multiplicities allowed):", int(insert_hist[:a].sum()),
          "minimum including all one-vertex moves:", best,
          "word:", ''.join(map(str, witness)), flush=True)
    for k in sorted({a, best, best+1}):
        counts, triangles = direct(witness, k)
        print("k", k, "subsets", comb(n,k), "red counts [min-first,max-first]",
              counts, "blue triangles", triangles, flush=True)
        assert triangles == 0 and bool(sum(counts)) == (k <= best)
```
