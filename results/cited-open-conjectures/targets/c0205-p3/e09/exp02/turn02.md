```python
import random
import time
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

def initial_layers(n, k):
    by_size = [1]
    for i in range(n):
        by_size = [a | (b << (1 << i)) for a, b in
                   zip(by_size + [0], [0] + by_size)]
    layers = [0]
    for s in range(n-k-1, 0, -1):
        layers.append(layers[-1] | by_size[s])
    return layers

def row_masks(a):
    return tuple(sum(1 << int(j) for j in np.flatnonzero(row)) for row in a)

def deletion_order(n, k, seed, mode):
    rng = random.Random(100003*mode + seed)
    noise = rng.choice((0.35, 0.7, 1.2, 1.8))
    split = rng.randint(n//2-2, n//2+2)
    shift = rng.randrange(-k, k+1)
    stretch = rng.uniform(-0.45, 0.45)
    scores = []
    for i in range(n):
        for j in range(n):
            dist = abs(i-j)
            if mode == 0:
                penalty = dist
            elif mode == 1:
                penalty = min(dist, n-dist)
            elif mode == 2:
                # Favor two dense blocks; retain sparse seam edges near the split.
                penalty = (0.25*dist if (i < split) == (j < split)
                           else 4 + 0.7*dist)
            else:
                # A linearly ordered band, with different offsets in the two halves.
                center = i + (shift if i < split else -shift)
                penalty = abs(j-center) + stretch*(j-i)
            scores.append((-penalty + rng.gauss(0, noise), i, j))
    return [(i,j) for _,i,j in sorted(scores)]

def descend(n, k, order, initial):
    I = np.arange(n)
    B = np.ones((n,n), dtype=bool)
    F = B.copy()
    dr = np.full(n,n)
    dc = dr.copy()
    M = I.copy()
    Z = [1]*n
    L = initial.copy()
    visits = 1
    best = None
    for i,j in order:
        if not F[i,j]:
            continue
        B[i,j] = False
        dr[i] -= 1
        dc[j] -= 1
        allowed = B & ~((dr[:,None] == k+1) & (dc == k+1))
        if not allowed[I,M].all():
            _, test = linear_sum_assignment(np.where(allowed, 0, n+1))
            if not allowed[I,test].all():
                B[i,j] = True
                dr[i] += 1
                dc[j] += 1
                continue
        lost = Z[j] << (1 << i)
        assert not lost & L[0]
        fresh = lost & L[1]
        for t in range(len(L)-1):
            L[t] |= lost & L[t+1]
        Z[j] |= lost
        F[i,j] = False
        if dr[i] == k+1:
            F[i,:] = False
        if dc[j] == k+1:
            F[:,j] = False
        for c in (range(n) if fresh else (j,)):
            tight = L[0] if c == j else fresh
            if tight:
                for r in np.flatnonzero(F[:,c]).tolist():
                    if tight & (Z[c] << (1 << r)):
                        F[r,c] = False
        _, M = linear_sum_assignment(np.where(allowed, ~F, n+1))
        assert allowed[I,M].all()
        f = int(F.sum())
        covered = int(F[I,M].sum())
        defect = f-covered
        visits += 1
        if best is None or defect < best[0]:
            best = (defect, visits-1, f, covered, row_masks(B),
                    tuple(M.tolist()), row_masks(F))
        if defect == 0:
            break
    return best, visits

for n,k in [(16,3), (18,4)]:
    started = time.monotonic()
    initial = initial_layers(n,k)
    hist = [Counter() for _ in range(4)]
    best = [None]*4
    visits = 0
    for seed in range(160):
        for mode in range(4):
            b,v = descend(n,k,deletion_order(n,k,seed,mode),initial)
            visits += v
            hist[mode][b[0]] += 1
            if best[mode] is None or b[0] < best[mode][0][0]:
                best[mode] = (b,seed)
        if min(x[0][0] for x in best) == 0 or time.monotonic()-started > 103:
            break
    print("n,k", n,k, "seeds per order type",seed+1,"retained visits",visits)
    for mode in range(4):
        print(("line","circle","two-block","shifted-line")[mode],
              "run-minimum histogram", sorted(hist[mode].items()))
    mode = min(range(4),key=lambda m:best[m][0][0])
    b,s = best[mode]
    print("best mode,seed,defect,accepted_deletions,|F|,matched_F:",
          mode,s,*b[:4])
    print("B =",b[4],"\nM =",b[5],"\nF =",b[6],flush=True)
    if b[0] == 0:
        break
```
