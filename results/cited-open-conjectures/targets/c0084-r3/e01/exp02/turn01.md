```python
from itertools import combinations
import numpy as np

def search(n):
    I = np.arange(n)
    bar = 2*n - 1
    subsets = [s for k in range(4) for s in combinations(range(n), k)]
    masks = np.array([sum(1 << i for i in s) for s in subsets])
    index = np.full(1 << n, -1, dtype=int)
    index[masks] = np.arange(len(masks))
    parts = np.repeat(np.array([s + (n,)*(3-len(s)) for s in subsets]), n, axis=0)
    mask = np.repeat(masks, n)
    p = np.tile(I, len(masks))
    F = len(p)
    rows = np.arange(F)
    letters = np.where((mask[:, None] >> I) & 1, bar-I, I)
    mark = letters[rows, p]
    tail = np.sort(np.where(I == p[:, None], -1, letters), axis=1)[:, :0:-1]
    win = np.column_stack((mark, tail))
    L = ((n-1)*(n-2)//2 + ((letters >= n)*(n-I)).sum(axis=1)
         + (letters < mark[:, None]).sum(axis=1))

    labels, maps = [], []
    def add(label, changes):
        r = np.arange(2*n)
        for i, j in changes:
            r[i], r[bar-i] = j, bar-j
        labels.append(label)
        maps.append(r)
    for i in range(n):
        add(("flip", i+1), [(i, bar-i)])
    for i, j in combinations(range(n), 2):
        add(("swap", i+1, j+1), [(i, j), (j, i)])
        add(("signed_swap", i+1, j+1), [(i, bar-j), (j, bar-i)])
    assert len(maps) == n*n

    A = np.empty((F, n*n), dtype=np.int32)
    keep = np.empty_like(A, dtype=bool)
    negbit = np.r_[np.zeros(n, dtype=int), 1 << I[::-1]]
    for t, r in enumerate(maps):
        y = r[win]
        block = index[negbit[y].sum(axis=1)]
        ay = np.minimum(y[:, 0], bar-y[:, 0])
        A[:, t] = np.where(block < 0, F, n*block + ay)
        keep[:, t] = (y[:, 1:-1] > y[:, 2:]).all(axis=1)

    # A reflection gives comparable windows, and projection to cosets is
    # order-preserving. Same-coset moves from a maximal window are downward.
    up = np.r_[L, -1][A] > L[:, None]
    def signed(v):
        return tuple(int(k+1 if k < n else k-2*n) for k in v)

    totals = np.zeros((2, 5), dtype=np.int64)
    first = None
    for top in combinations(range(n), 3):
        dominated = (parts >= top).all(axis=1)
        topblock = index[sum(1 << i for i in top)]
        for choice, j in enumerate(top[1:]):
            w = n*topblock + j
            inside = dominated & (mark <= mark[w])
            deg = np.r_[inside, False][A].sum(axis=1)
            assert deg[w] == L[w] and (deg[inside] >= L[w]).all()
            hits = up & np.r_[inside & (deg > L[w]), False][A]
            zero = inside & (deg == L[w])
            needs_lookup = zero & hits.any(axis=1)
            hidden = needs_lookup & (hits & ~keep).any(axis=1)
            bad = needs_lookup & ~(hits & keep).any(axis=1)
            totals[choice] += [1, inside.sum(), needs_lookup.sum(), hidden.sum(), bad.sum()]

            if n == 6 and top == (2, 3, 4) and j == 3:
                x = n*index[(1 << 4) | (1 << 5)] + 2
                t, s = labels.index(("flip", 4)), labels.index(("swap", 3, 4))
                reg = (int(L[w]), int(deg[x]), int(deg[A[x,t]]), int(deg[A[x,s]]))
                print("seed (length, bottom, hidden, visible):", reg, flush=True)
                assert reg == (23, 23, 24, 24)
                assert hits[x,t] and hits[x,s] and not keep[x,t] and keep[x,s]

            if bad.any() and first is None:
                x = int(np.flatnonzero(bad)[0])
                t = int(np.flatnonzero(hits[x])[0])
                visible = np.flatnonzero(up[x] & keep[x] & np.r_[inside, False][A[x]])
                first = dict(n=n, w=signed(win[w]), x=signed(win[x]),
                             length_w=int(L[w]), degree_x=int(deg[x]),
                             hidden=(labels[t], signed(maps[t][win[x]]), int(deg[A[x,t]])),
                             visible=[(labels[k], signed(maps[k][win[x]]), int(deg[A[x,k]]))
                                      for k in visible])
    print("n =", n, "rows -b,-c; columns tops, pairs, zero needing lookup,"
          " zero with hidden positive, counterexamples:", totals.tolist(), flush=True)
    if first is not None:
        print("CANDIDATE", first, flush=True)
    return first is not None

found = False
for n in range(3, 13):
    found = search(n) or found
    if found and n >= 6:
        break
```
