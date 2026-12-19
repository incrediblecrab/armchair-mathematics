```python
from itertools import combinations
from functools import lru_cache
import numpy as np

# Physical alphabet: 0 = lower rank, 1 = higher rank, 2 = anchor.
V = np.arange(12)
words = np.zeros((924, 12), dtype=np.int8)
for row, ones in enumerate(combinations(range(12), 6)):
    words[row, list(ones)] = 1

S = np.array(list(combinations(range(12), 7)))
P = S[:, [0, 6, 1, 5, 2, 4, 3]]
I = np.minimum(P[:, :-1], P[:, 1:])
J = np.maximum(P[:, :-1], P[:, 1:])
trie = [{}]
counts = []
for cut in range(13):
    # If i < cut <= j, then j is scanned before i.
    crossed = (V[:, None] < cut) & (cut <= V[None, :])
    w_i, w_j = words[:, :, None], words[:, None, :]
    blue = np.where(crossed, w_j >= w_i, w_i >= w_j)
    hit = blue[:, I[:, 0], J[:, 0]].copy()
    for e in range(1, 6):
        hit &= blue[:, I[:, e], J[:, e]]
    good = np.flatnonzero(~hit.any(axis=1))
    counts.append(len(good))
    for ix in good:
        w = words[ix].tolist()
        u = 0
        for c in w[:cut] + [2] + w[cut:]:
            if c not in trie[u]:
                trie[u][c] = len(trie)
                trie.append({})
            u = trie[u][c]
print("pair survivors by physical cut:", counts, "sum:", sum(counts), flush=True)

# Minimize the trie bottom-up. A full anchored ternary word is accepted
# iff its projections on (0,1), (0,2), (1,2) all reach a terminal.
classes = {}
canon = [-1] * len(trie)
T = []
for u in reversed(range(len(trie))):
    key = tuple(canon[trie[u][c]] if c in trie[u] else -1 for c in range(3))
    if key not in classes:
        classes[key] = len(T)
        T.append(key)
    canon[u] = classes[key]
root = canon[0]
leaf = classes[(-1, -1, -1)]

@lru_cache(None)
def paths(a, b, c, before):
    if (a, b, c) == (leaf, leaf, leaf):
        return (1,) + (0,) * 18
    total = [0] * 19
    for letter, (x, y, z) in enumerate((
        (T[a][0], T[b][0], c),
        (T[a][1], b, T[c][0]),
        (a, T[b][1], T[c][1]),
        (T[a][2], T[b][2], T[c][2]),
    )):
        if min(x, y, z) < 0:
            continue
        sub = paths(x, y, z, before and letter != 3)
        shift = int(before and letter != 3)
        for i in range(19 - shift):
            total[i + shift] += sub[i]
    return tuple(total)

full = paths(root, root, root, True)
print("three-pair compatible anchored words by physical cut:", full,
      "sum:", sum(full), "DP states:", paths.cache_info().currsize)
```
