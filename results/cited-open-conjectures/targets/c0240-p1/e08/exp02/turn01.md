```python
from collections import Counter
from itertools import combinations
import numpy as np

n = 19
full = (1 << n) - 1
target = 4096  # A stronger test: can a family without a one-placement hole even tie?
focus = (0, 4, 8)

def canonical(T):
    return min(tuple(sorted((t - a) % n for t in T)) for a in T)

reps = sorted({canonical(T) for T in combinations(range(n), 3)})
assert len(reps) == 51 and canonical(focus) == focus

for sign in (1, -1):
    D = sorted({(x + sign*y) % n for x in (0, 1, 3) for y in (0, 4, 8, 13)})
    blocks = [sum(1 << ((x+t) % n) for x in D) for t in range(n)]
    assert len(D) == 12
    placements = {}
    for t, b in enumerate(blocks):
        h = b
        while True:
            placements[h] = placements.get(h, 0) | (1 << t)
            if not h:
                break
            h = (h-1) & b
    weights = Counter(placements.values())
    masks = np.array(sorted(weights), dtype=np.int32)
    w = np.array([weights[int(m)] for m in masks], dtype=np.int32)
    multi = np.array([int(m).bit_count() >= 2 for m in masks])
    assert all(w[(masks & (1 << t)) != 0].sum() == 4096 for t in range(n))

    def prune(M, W):
        rounds = []
        while len(M) and int(W.sum()) >= target:
            sub = np.zeros(1 << n, dtype=np.int32)
            sub[M] = W
            for j in range(n):
                stride = 1 << j
                a = sub.reshape(-1, 2*stride)
                a[:, stride:] += a[:, :stride]
            compatible = W.sum() - sub[full ^ M]
            keep = compatible >= target
            rounds.append((int(compatible.max()), int(W[keep].sum())))
            if keep.all():
                break
            M, W = M[keep], W[keep]
        return int(W.sum()), rounds

    print("sign", sign, "D", D, flush=True)
    stats, unresolved = [], []
    for T in [focus] + [R for R in reps if R != focus]:
        b0, b1, b2 = (blocks[t] for t in T)
        pairs = [(a & b).bit_count() for a, b in combinations((b0, b1, b2), 2)]
        triple = (b0 & b1 & b2).bit_count()
        parts = np.full(len(masks), -1, dtype=np.int8)
        for i, t in enumerate(T):
            parts[(parts < 0) & ((masks & (1 << t)) != 0)] = i
        pool = parts >= 0
        size = int(w[pool].sum())
        assert size == 3*4096 - sum(1 << r for r in pairs) + (1 << triple)
        active = pool & multi
        start = int(w[active].sum())
        left, rounds = prune(masks[active], w[active])
        stats.append((size, start, left, len(rounds)))
        if left >= target:
            unresolved.append(T)
        if T == focus:
            print("focus: pair/triple overlaps", pairs, triple,
                  "first-star parts (holes,masks)",
                  [(int(w[parts==i].sum()), int((parts==i).sum())) for i in range(3)],
                  "pool", size, "multiply placed", start,
                  "peeling (max compatible weight, surviving weight)", rounds,
                  "remaining", left, flush=True)
    print("51 translation classes: ranges for pool, multiply placed, remaining, rounds",
          [(min(c), max(c)) for c in zip(*stats)])
    print("round-count histogram", sorted(Counter(s[3] for s in stats).items()),
          "unresolved", unresolved, flush=True)
```
