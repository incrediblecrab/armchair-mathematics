```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, islice
from math import comb
import numpy as np

def decode(n, mask):
    red = np.zeros((n, n), dtype=bool)
    for t, (i, j) in enumerate(combinations(range(n), 2)):
        red[i, j] = red[j, i] = bool((mask >> t) & 1)
    assert mask >> comb(n, 2) == 0
    return red

def layouts(b, n):
    for extras in combinations_with_replacement(range(b), n - b):
        sizes = [1] * b
        for v in extras:
            sizes[v] += 1
        word = tuple(v for v, s in enumerate(sizes) for _ in range(s))
        for cut in range(1, n):
            if word[cut - 1] == word[cut]:
                yield word[cut:] + word[:cut], tuple(sizes), cut

def longest(blue, words):
    batch, n = words.shape
    row = np.ones((batch, n), dtype=np.uint8)
    col = row.copy()
    for d in range(1, n):
        edge = blue[words[:, :-d], words[:, d:]]
        # For (i,j) of span d, col[j] and row[i] still cover only
        # shorter spans. Compute both orientations before updating either.
        lr = np.where(edge, 1 + col[:, d:], 0)
        rl = np.where(edge, 1 + row[:, :-d], 0)
        np.maximum(row[:, :-d], lr, out=row[:, :-d])
        np.maximum(col[:, d:], rl, out=col[:, d:])
    return row.max(axis=1)  # Only paths whose first step is left-to-right.

def literal_count(red, p, cycle):
    n = len(red)
    order = list(range(p)) if cycle else [
        t // 2 if t % 2 == 0 else p - 1 - t // 2 for t in range(p)
    ]
    edges = list(zip(order, order[1:]))
    if cycle:
        edges.append((p - 1, 0))
    tuples = combinations(range(n), p)
    hits = seen = 0
    first = None
    while part := list(islice(tuples, 32768)):
        x = np.asarray(part, dtype=np.uint8)
        valid = np.ones(len(x), dtype=bool)
        for i, j in edges:
            valid &= red[x[:, i], x[:, j]] == cycle
        hits += int(valid.sum())
        seen += len(x)
        if first is None and valid.any():
            first = (x[np.flatnonzero(valid)[0], order] + 1).tolist()
    assert seen == comb(n, p)
    return hits, seen, first

def run(b, n, k, ell, mask):
    base = decode(b, mask)
    assert literal_count(base, k, True)[0] == 0
    assert literal_count(base, ell - 1, False)[0] == 0
    blue = ~base  # Blue diagonal gives blue edges within each clique.
    hist = Counter()
    best = n + 1
    stream = layouts(b, n)
    while group := list(islice(stream, 1024)):
        words = np.asarray([g[0] for g in group], dtype=np.uint8)
        score = longest(blue, words)
        vals, counts = np.unique(score, return_counts=True)
        hist.update(dict(zip(map(int, vals), map(int, counts))))
        idx = int(score.argmin())
        if int(score[idx]) < best:
            best = int(score[idx])
            winner = group[idx]

    vectors = comb(n - 1, n - b)
    assert sum(hist.values()) == vectors * (n - b)
    word, sizes, cut = winner
    expanded_mask = sum(
        1 << t for t, (i, j) in enumerate(combinations(range(n), 2))
        if base[word[i], word[j]]
    )
    expanded = decode(n, expanded_mask)
    rc = literal_count(expanded, k, True)
    ap = literal_count(expanded, ell, False)
    assert rc[0] == 0 and ((ap[0] == 0) == (best < ell))
    print("k,ell,N:", (k, ell, n), "vectors:", vectors,
          "internal cuts tested:", sum(hist.values()))
    print("longest blue AP (vertices) -> number of cuts:", sorted(hist.items()))
    print("minimum:", best, "minimizing sizes:", sizes,
          "cut after this many vertices of the unrotated word:", cut)
    print("expanded red mask:", hex(expanded_mask))
    print("literal red MC count / tuples:", rc[:2],
          "literal blue AP count / tuples:", ap[:2],
          "first blue AP traversal (1-based):", ap[2], flush=True)

run(22, 27, 5, 7, 0x154e3c507c7f0fc1fe1ff8ff83ff87ff82fffd7ffefffa0bfff1fff40)
run(24, 28, 4, 9, 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00)
```
