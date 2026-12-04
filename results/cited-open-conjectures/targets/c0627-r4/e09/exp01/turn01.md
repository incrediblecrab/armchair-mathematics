```python
from itertools import combinations
from collections import Counter
import numpy as np

P = np.array([1, 3, 9, 27], dtype=np.int16)
X = (np.arange(81)[:, None] // P % 3).astype(np.int16)
add = ((X[:, None] + X) % 3) @ P
neg = (-X % 3) @ P
third = neg[add]
A = add.tolist()

def cap_levels(dim, stop):
    n = 3**dim
    B = (0,) + tuple(3**i for i in range(dim))
    BS = set(B)
    Y, p = X[:n, :dim], P[:dim]
    Z = Y.copy()
    Z[:, 0] = (1 - Y.sum(axis=1)) % 3
    gens = [(Z @ p).tolist(), (np.roll(Y, 1, axis=1) @ p).tolist()]
    pivot = {}
    for u in range(n):
        if Y[u, -1]:
            z = Y[:, -1] * Y[u, -1] % 3
            Z = (Y - z[:, None] * Y[u]) % 3
            Z[:, -1] = z
            pivot[u] = (Z @ p).tolist()
    reps = [()]
    for size in range(len(B), stop + 1):
        yield [B + s for s in reps]
        if size == stop or not reps:
            return
        seen, new = set(), []
        for s in reps:
            C = B + s
            bad = set(C) | {int(third[a, b]) for a, b in combinations(C, 2)}
            for u in range(n):
                if u in bad:
                    continue
                t = tuple(sorted(s + (u,)))
                if t in seen:
                    continue
                new.append(t)
                seen.add(t)
                todo = [t]
                while todo:
                    f = todo.pop()
                    for g in gens + [pivot[v] for v in f if v in pivot]:
                        e = tuple(sorted(g[x] for x in B + f if g[x] not in BS))
                        if e not in seen:
                            seen.add(e)
                            todo.append(e)
        reps = new

def layers(tokens):
    d = [{0}] + [set() for _ in tokens]
    for i, a in enumerate(tokens):
        for j in range(i + 1, 0, -1):
            d[j].update(A[a][x] for x in d[j-1])
    return d

def gaps(d):
    H = np.ones((9, 81), dtype=np.int16)
    for j in range(9):
        for k in (12-j, 3-j):
            if 0 <= k < len(d):
                H[j, list(d[k])] = 0
    # Number of uncovered x for (j,k,v): x and -v-x are both holes.
    return np.einsum("jx,kvx->jkv", H, H[:, third])

def relations(points):
    C = np.array(points, dtype=int)
    E = np.vstack((X[C].T, np.ones(len(C), dtype=np.int16)))
    piv, row = [], 0
    for i in range(len(C)):
        r = next((r for r in range(row, 5) if E[r, i]), None)
        if r is None:
            continue
        E[[row, r]] = E[[r, row]]
        E[row] = E[row] * E[row, i] % 3
        for r in range(5):
            if r != row:
                E[r] = (E[r] - E[r, i] * E[row]) % 3
        piv.append(i)
        row += 1
    free = sorted(set(range(len(C))) - set(piv))
    N = 3**len(free)
    D = np.zeros((N, len(C)), dtype=np.int16)
    D[:, free] = np.arange(N)[:, None] // (3**np.arange(len(free))) % 3
    D[:, piv] = (-D[:, free] @ E[:row, free].T) % 3
    D = D[1:]
    if len(D):
        D = D[D[np.arange(len(D)), (D != 0).argmax(axis=1)] == 1]
    S = (D != 0).astype(np.int16)
    j = D.sum(axis=1) // 3
    k = S.sum(axis=1) - j
    v = ((S @ X[C]) % 3) @ P
    return j, k, v

def score(points, G):
    g = G[relations(points)]
    return len(g), int((g == 0).sum()), 81-int(g.min()) if len(g) else 0

first = {}
for dim, stop in ((3, 13), (4, 8)):
    for reps in cap_levels(dim, stop):
        if not reps or len(reps[0]) < 7:
            continue
        h = len(reps[0])
        for W in (14, 15):
            if not h <= W <= 2*h:
                continue
            stat = Counter()
            for C in reps:
                for doubled in combinations(C, W-h):
                    stat["weighted"] += 1
                    d = layers(C + doubled)
                    if 0 in d[12]:
                        continue
                    stat["12-miss"] += 1
                    if W == 15 and len(d[10]) == 81:
                        continue
                    stat["unresolved"] += 1
                    G = gaps(d)
                    # W=15: cover exactly ten fully reserved carriers. Any
                    # pattern with eleven contains a ten-carrier subpattern.
                    losses = (0,) if W == 14 else range(max(0, h-10), min(3,h)+1)
                    for m in losses:
                        for lost in combinations(C, m):
                            active = tuple(a for a in C if a not in lost)
                            stat["active-tested"] += 1
                            if score(active, G)[1]:
                                stat["active-pass"] += 1
                                continue
                            # First probe the extension with all free fully
                            # reserved carriers at one residue, pruning prefixes.
                            end = 13 if W == 14 else 10
                            pts = active
                            while len(pts) < end:
                                pts += (0,)
                                if score(pts, G)[1]:
                                    break
                            else:
                                stat["repeated-extension-miss"] += 1
                                if (dim,W,h) not in first:
                                    first[dim,W,h] = (C, doubled, lost, pts, score(pts,G),
                                                      [len(s) for s in d])
            print("dim,W,h,cap-orbits:", dim,W,h,len(reps),
                  "counts:",dict(stat),flush=True)
            if (dim,W,h) in first:
                print("FIRST (cap,doubled,lost-active,eligible,pairs/pass/max-union,layers):",
                      first[dim,W,h],flush=True)
```
