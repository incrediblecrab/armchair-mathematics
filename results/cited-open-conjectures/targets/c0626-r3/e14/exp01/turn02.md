```python
from itertools import permutations
from functools import lru_cache
from collections import Counter
import numpy as np

raw = np.load("egz85_paircore_low_v1.npz")
reps = {}
for q in (5, 6):
    p = 3**np.arange(q)
    dig = np.arange(3**q)[:, None] // p % 3
    act = (dig[:, np.array(list(permutations(range(q)))] @ p).T
    @lru_cache(None)
    def canon(xs):
        a = np.sort(act[:, xs], axis=1)
        return tuple(map(int, a[np.lexsort(a[:, ::-1].T)[0]]))
    keys = {canon(tuple(map(int, xs))) for xs in raw[f"q{q}"]}
    todo = set(keys)
    roots = []
    sizes = []
    while todo:
        root = min(todo)
        roots.append(root)
        todo.remove(root)
        stack = [root]
        size = 0
        while stack:
            xs = stack.pop()
            size += 1
            for i, u in enumerate(xs):
                for j in np.flatnonzero(dig[u]):
                    z = dig[list(xs)].copy()
                    z[i] = dig[p[j]]
                    v = z[:, j] * dig[u, j] % 3
                    z = (z - v[:, None]*dig[u]) % 3
                    z[:, j] = v
                    key = canon(tuple(sorted(map(int, z @ p))))
                    assert key in keys
                    if key in todo:
                        todo.remove(key)
                        stack.append(key)
        sizes.append(size)
    reps[q] = roots
    print("rank", q, "frame-permutation classes", len(keys),
          "unmarked affine classes", len(roots), "orbit sizes", Counter(sizes))
np.savez_compressed("egz85_paircore_reps_v1.npz",
                    **{f"q{q}": np.array(v) for q,v in reps.items()})

q = 6
p = 3**np.arange(5)
V = np.arange(243)[:,None] // p % 3
neg = (-V % 3) @ p
plus = ((V[:,None] + V) % 3) @ p
Y = (np.arange(3**10)[:,None] // (3**np.arange(10)) % 3).astype(np.int16)
w = Y.sum(1)
ix = np.flatnonzero(w%3 == 0)
b = Y[ix]
bp = (-b) % 3
baseh = (45-w[ix])//3
basehp = (45-bp.sum(1))//3
stats = Counter()
pending = []
for ci,xs in enumerate(reps[q]):
    # Drop the last barycentric coordinate; the last frame label becomes 0.
    R = V[np.array([1,3,9,27,81,243,*xs])%243]
    sums = ((Y @ R % 3) @ p)
    slow = neg[sums[ix]]
    support = (((b != 0) @ R % 3) @ p)
    for short in range(10):
        H = {}
        for h in range(16):
            for flag in (0,1):
                mask = w == h
                if flag:
                    mask = mask & (Y[:,short] != 2)
                H[h,flag] = np.bincount(sums[mask], minlength=243) > 0
        @lru_cache(None)
        def blocked(h,f,j,g):
            # For this opposite pair to fail, the sum of its two carry
            # targets must belong to the sum of the two hole sets.
            holes1 = np.flatnonzero(~H[h,f])
            holes2 = np.flatnonzero(~H[j,g])
            return np.bincount(plus[np.ix_(holes1,holes2)].ravel(),
                               minlength=243) > 0
        f = (b[:,short] == 2).astype(int)
        g = (bp[:,short] == 2).astype(int)
        def works(i,ip,idx):
            h = baseh[idx]-i
            j = basehp[idx]-ip
            shift = support[idx] if i == 0 else plus[support[idx],slow[idx]]
            target = neg[shift]
            keys = np.stack((h,f[idx],j,g[idx]), axis=1)
            uk, inv = np.unique(keys, axis=0, return_inverse=True)
            out = np.empty(len(idx), dtype=bool)
            for k, row in enumerate(uk):
                use = inv == k
                out[use] = ~blocked(*row)[target[use]]
            return out
        kernel = np.flatnonzero(slow == 0)
        if works(0,0,kernel).any():
            stats["all lifts excluded by core opposite pair"] += 1
            continue
        win = works(1,2,np.arange(len(b)))
        unresolved = np.flatnonzero(np.bincount(slow[win], minlength=243) == 0)
        stats["marked cores after core test"] += 1
        stats["(marked core,s mod 3) excluded by paired extras"] += 243-len(unresolved)
        stats["(marked core,s mod 3) open"] += len(unresolved)
        pending.extend((ci,short,int(s)) for s in unresolved)
print("rank 6:", stats)
print("first open triples (class,short,s mod 3):", pending[:12])
np.save("egz85_paircore_pending_v1.npy", np.array(pending,dtype=np.int16).reshape(-1,3))
```
