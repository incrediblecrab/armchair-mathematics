```python
import itertools, random
import numpy as np
from collections import Counter
from sympy import Matrix

rng = random.Random(39137)
counts = Counter()
best = None

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask

def test(F):
    global best
    n = len(F)
    allv = (1 << n) - 1
    C = [0] * (1 << n)
    for s in range(1, 1 << n):
        b = s & -s
        C[s] = C[s ^ b] | b | F[b.bit_length()-1]
    M = np.array([[2*((F[i] >> j) & 1) - ((C[F[i]] >> j) & 1)
                   for j in range(n)] for i in range(n)], dtype=np.int64)
    D = abs(round(np.linalg.det(M)))
    if not D:
        return
    N = np.rint(np.linalg.inv(M)*D).astype(np.int64)
    assert np.array_equal(M @ N, D*np.eye(n, dtype=np.int64))
    cols = np.flatnonzero(N.min(axis=0) >= 0)
    rows = np.flatnonzero(N.min(axis=1) >= 0)
    for k0 in cols:
        k = int(k0)
        if not F[k]:
            continue
        w = list(map(int, N[:, k]))
        W = [0]*(1 << n)
        for s in range(1, 1 << n):
            b = s & -s
            W[s] = W[s ^ b] + w[b.bit_length()-1]
        if any(2*W[s] > W[C[s]] for f in F for s in subsets(f) if s != f):
            continue
        for l0 in rows:
            l = int(l0)
            if not w[l]:
                continue
            y = list(map(int, N[l, :]))
            for d in members(F[k]):
                if d == l:
                    continue
                counts["admissible marked triples"] += 1
                A = [0]*n
                for v in range(n):
                    if y[v]:
                        for u in members(F[v]):
                            if 2*w[u] > D*(v==k and u==d):
                                A[u] |= sum(1 << j for j in members(F[u]) if w[j])
                seen = 1 << l
                dist = 0
                while not (seen >> d) & 1:
                    more = seen
                    for i in members(seen):
                        more |= A[i]
                    assert more != seen, (F, k, d, l, w, y)
                    seen = more
                    dist += 1
                if best and dist < best[0][0]:
                    continue
                for S in range(1, allv):
                    if not (S >> l) & 1 or (S >> d) & 1:
                        continue
                    union = separate = 0
                    for v in range(n):
                        U = F[v] & S
                        supply = 2*W[U]
                        union += y[v]*min(supply, W[C[U] & ~S])
                        separate += y[v]*min(supply, sum(W[F[u] & ~S] for u in members(U)))
                    demand = D*w[l]
                    assert union >= demand
                    score = (dist, int(union==demand and separate>union),
                             int(separate>union), int(union==demand), -n)
                    if best is None or score > best[0]:
                        best = (score, F[:], D, k, d, l, w, y, S, union, separate, demand)
                        print("best", best, flush=True)

for n in (3,4,5,6,7,8):
    pairs = list(itertools.combinations(range(n), 2))
    seq = (itertools.product(range(3), repeat=len(pairs)) if n<=4 else
           ([rng.choices(range(3), weights=(2,3,3))[0] for _ in pairs] for _ in range(16000)))
    for digits in seq:
        F = [0]*n
        for (i,j),a in zip(pairs,digits):
            if a==1: F[i] |= 1<<j
            if a==2: F[j] |= 1<<i
        test(F)
print(counts, "final", best)
```
