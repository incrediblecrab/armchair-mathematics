```python
from itertools import permutations
from pathlib import Path
import numpy as np
from time import monotonic

# A systematic presentation in barycentric coordinates: q frame labels
# e_i, then 10-q further columns, each with coordinate sum 1 mod 3.
out = {}
for q in range(1, 7):
    start = monotonic()
    p = 3**np.arange(q)
    codes = np.arange(3**q)
    dig = (codes[:, None] // p) % 3
    wt = dig.sum(axis=1)
    point = codes[wt % 3 == 1]
    add = (((dig[:, None, :] + dig[None, :, :]) % 3) @ p).astype(np.int16)
    neg = ((-dig % 3) @ p).astype(np.int16)
    dif = add[:, neg]
    perms = np.array(list(permutations(range(q))))
    act = (dig[:, perms] @ p).T.astype(np.int16)
    roots = list(map(int, p))
    keep = []
    level = [0]*11

    def scan(extra, labels, stab, z, sizes, hasdup):
        # z = determined pivot usages for each choice of free usages;
        # sizes counts the use of free columns alone.
        level[len(labels)] += 1
        lo = extra[-1] if extra else 0
        xs = point[point >= lo]
        if len(stab) > 1:
            xs = xs[np.min(act[np.ix_(stab, xs)], axis=0) == xs]
        forbid = set(labels) if hasdup else set()
        for i, u in enumerate(labels):
            for v in labels[:i]:
                # Three distinct block indices on a ternary zero triple:
                # take that triple twice in the doubled sequence.
                forbid.add(int(neg[add[u, v]]))
        xs = np.array([x for x in xs if x not in forbid], dtype=int)
        if not len(xs):
            return
        z1 = dif[np.ix_(xs, z)]  # xs-z, negate below for z-xs
        z1 = neg[z1]
        z2 = add[np.ix_(xs, z)]
        good = ~(((wt[z1] + sizes + 1 == 15) |
                  (wt[z2] + sizes + 2 == 15)).any(axis=1))
        if len(labels) == 9:
            keep.extend(tuple(extra) + (int(x),) for x in xs[good])
            return
        ns = np.concatenate((sizes, sizes+1, sizes+2))
        for i in np.flatnonzero(good):
            x = int(xs[i])
            scan(extra+[x], labels+[x], stab[act[stab, x] == x],
                 np.concatenate((z, z1[i], z2[i])), ns, hasdup or x in labels)

    scan([], roots, np.arange(len(act)), np.array([0]), np.array([0]), False)
    out[f"q{q}"] = np.asarray(keep, dtype=np.int16).reshape(-1, 10-q)
    print("tag rank", q, "surviving presentations", len(keep),
          "prefix nodes", level[q:10], "seconds", round(monotonic()-start, 2),
          flush=True)
np.savez_compressed("egz85_paircore_low_v1.npz", **out)
```
