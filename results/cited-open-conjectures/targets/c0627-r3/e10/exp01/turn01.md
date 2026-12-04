```python
from itertools import product
from collections import Counter
from math import comb
from time import monotonic
import numpy as np

V = np.array(list(product(range(5), repeat=4)), dtype=np.int16)
weights = np.array([125, 25, 5, 1], dtype=np.int16)
plus = ((V[:, None] + V) % 5) @ weights
minus = ((V[None, :] - V[:, None]) % 5) @ weights
directions = np.array([v for v in V if next((int(x) for x in v if x), 0) == 1])
kernels = np.array([np.flatnonzero(V @ d % 5 == 0) for d in directions])
assert kernels.shape == (156, 125)

def site(u, h):
    return int(np.array([u & 1, (u >> 1) & 1, (u >> 2) & 1, h % 5]) @ weights)

def table(B, limit=25):
    D = np.zeros((limit + 1, 625), dtype=np.int64)
    D[0, 0] = 1
    for i, g in enumerate(B):
        n = min(i + 1, limit)
        D[1:n+1] += D[:n][:, minus[g]]
    assert list(D.sum(axis=1)) == [comb(len(B), s) for s in range(limit+1)]
    return D

def screen(B):
    assert len(B) == 25 and not np.any(V[B].sum(axis=0) % 5)
    D = table(B)
    assert D[5, 0] == D[20, 0] == 0
    F = D[6:17].copy()  # row j-1 is N_{20-j}^{-v}(B) by complementation
    assert np.array_equal(F, D[19:8:-1][:, minus[:, 0]])
    for j, row in enumerate(F, 1):
        m = int(row.min())
        if m:
            return ("full", j, m), F
    good = np.flatnonzero(F[4, kernels].min(axis=1) > 0)
    if len(good):
        return ("kernel", len(good), tuple(map(int, directions[good[0]]))), F
    return ("search",), F

def verify36(S):
    N = int(table(S, 20)[20, 0])
    A = []
    for proj in (V[S] @ directions.T % 5).T:
        P = np.zeros((21, 5), dtype=np.int64)
        P[0, 0] = 1
        for g in proj:
            P[1:] += np.roll(P[:-1], int(g), axis=1)
        A.append(int(P[20, 0]))
    assert sum(A) == 31 * comb(36, 20) + 125 * N
    print("length36", Counter(S), "N20", N, "projection sum", sum(A), flush=True)
    assert N == 0

def grow(B, F, seconds=6):
    # At an avoiding prefix T, M[t-1,v] = N_{20-t}^{-v}(BT).
    # All legal next terms are exactly the zeros of row 0, subject to order.
    ends = monotonic() + seconds
    counts, best = [1] + [0]*11, ()
    def dfs(P, M, C):
        nonlocal best
        if monotonic() > ends:
            raise TimeoutError
        l = len(P) + 1
        counts[l] += len(C)
        if l > len(best):
            best = P + (int(C[0]),)
        if l == 11:
            verify36(B + list(best))
            return True
        for i, g in enumerate(C):
            tail = C[i:]
            C2 = tail[M[1, plus[g, tail]] == 0]
            if len(C2):
                M2 = M[:-1] + M[1:][:, plus[g]]
                if dfs(P + (int(g),), M2, C2):
                    return True
        return False
    C = np.flatnonzero(F[0] == 0)
    try:
        found = bool(len(C)) and dfs((), F, C)
        status = "found" if found else "exhaustive"
    except TimeoutError:
        status = "partial"
    assert table(B + list(best), 20)[20, 0] == 0
    return status, counts, best

mult = (3,4,0,0,4,0,4,0,4,0,4,0,0,0,1,1)
for d, aa in [(2, range(5)), (3, range(5)), (1, (2,3))]:
    for a in aa:
        B = []
        for i, m in enumerate(mult):
            u, b = i % 8, i // 8
            h = a+d*b if u == 6 else b+1-d if u == 7 else b
            B.extend([site(u, h)]*m)
        cert, F = screen(B)
        print("twist d,a", d, a, cert,
              grow(B, F) if cert[0] == "search" else "", flush=True)

# Subtract an affine function of the three prefix bits to set the base
# heights at 1,2,4,7 to zero (these four prefixes are affinely independent).
# Total height zero then forces h6=-h3-h5. The split adds net height zero.
hist = Counter()
unscreened = []
min_full = {}
for split, x, y in product((3,5,6,7), range(5), range(5)):
    h = {1:0, 2:0, 4:0, 7:0, 3:x, 5:y, 6:(-x-y)%5}
    B = []
    for u in range(1,8):
        offsets = (0,0,1,-1) if u == split else (0,)*(3 if u in (1,2,4) else 4)
        B.extend(site(u, h[u]+e) for e in offsets)
    cert, F = screen(B)
    key = cert[:2] if cert[0] == "full" else cert[:1]
    hist[key] += 1
    if cert[0] == "full":
        min_full[key] = min(min_full.get(key, cert[2]), cert[2])
    if cert[0] == "search":
        unscreened.append((split, x, y, int((F[0] == 0).sum())))
print("split screen histogram", dict(hist), "least indexed full-layer counts", min_full)
print("remaining (split,h3,h5,number of legal first terms)", unscreened)
```
