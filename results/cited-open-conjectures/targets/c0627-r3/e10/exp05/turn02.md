```python
from itertools import combinations, product
from functools import lru_cache
import numpy as np

# Test the same 12-term carry obstruction on arbitrary ternary cap cores,
# not just Boolean ones. Encode a point by sum(x_i * 3**i).
P = np.array([[(v // 3**i) % 3 for i in range(4)] for v in range(81)], dtype=np.int32)
base = np.array([1, 3, 9, 27])
add = ((P[:, None] + P[None, :]) % 3) @ base
neg = (-P % 3) @ base
diff = add[:, neg]
third = neg[add]
direction = np.minimum(np.arange(81), neg)
packed = P @ np.array([1, 32, 1024, 32768], dtype=np.int32)
lut = np.array([(i & 31) % 3 + 3 * ((i >> 5) % 3) for i in range(1024)], dtype=np.int16)

@lru_cache(None)
def fills(m):
    return np.array([f for f in product(range(3), repeat=m) if sum(f) == 8],
                    dtype=np.int32).T.copy()

def children(tables, anchor_len, ambient):
    for start in range(0, len(tables), 256):
        T = tables[start:start+256]
        ix = np.arange(len(T))
        ok = np.ones((len(T), ambient), dtype=bool)
        if T.shape[1] > anchor_len:
            ok &= np.arange(ambient)[None, :] > T[:, -1, None]
        ok[ix[:, None], T] = False
        for a, b in combinations(range(T.shape[1]), 2):
            ok[ix, third[T[:, a], T[:, b]]] = False
        i, v = np.nonzero(ok)
        if len(i):
            yield np.column_stack((T[i], v)).astype(np.int16)

example = None
def without_trade(T):
    global example
    n = T.shape[1]
    if n < 8:
        return T
    live = np.ones(len(T), dtype=bool)
    F = fills(n-4)
    for Q in combinations(range(n), 4):
        if not live.any():
            break
        a, b, c, d = Q
        rest = [j for j in range(n) if j not in Q]
        for j, k, l in ((b,c,d), (c,b,d), (d,b,c)):
            # Opposite corners a,j and k,l have the same midpoint.
            sel = np.flatnonzero(live & (add[T[:,a], T[:,j]] == add[T[:,k], T[:,l]]))
            if not len(sel):
                continue
            U = T[sel]
            u = direction[diff[U[:,k], U[:,a]]]
            v = direction[diff[U[:,l], U[:,a]]]
            raw = packed[U[:,rest]] @ F + packed[U[:,Q]].sum(axis=1, dtype=np.int32)[:,None]
            y = direction[lut[raw & 1023] + 9 * lut[raw >> 10]]
            hit = (y == u[:,None]) | (y == v[:,None])
            if example is None and hit.any():
                i, h = np.argwhere(hit)[0]
                example = (U[i].tolist(), U[i,[a,j,k,l]].tolist(),
                           list(zip(U[i,rest].tolist(), F[:,h].tolist())))
            live[sel[hit.any(axis=1)]] = False
    return T[live]

# Eleven cap points have 55 pairs in 40 directions. Parallel pairs must
# be disjoint, giving a rectangle. Normalize it by an affine map. Extend
# its two edge vectors to an affine frame in the span of the cap.
for dim in (2, 3, 4):
    anchor = [0,1,3,4] + [3**i for i in range(2,dim)]
    tables = np.array([anchor], dtype=np.int16)
    print("affine dimension", dim, "anchor", anchor, flush=True)
    for n in range(len(anchor)+1, 12):
        kept = []
        tested = 0
        for batch in children(tables, len(anchor), 3**dim):
            tested += len(batch)
            for s in range(0, len(batch), 2048):
                out = without_trade(batch[s:s+2048])
                if len(out):
                    kept.append(out)
        tables = np.concatenate(kept) if kept else np.empty((0,n), dtype=np.int16)
        print(" size", n, "cap extensions", tested, "without rectangle trade", len(tables),
              flush=True)
        if not len(tables):
            break
    if len(tables):
        print("remaining 11-site cores (first 10):", tables[:10].tolist())

# Trade check: take two parallel pairs (b1,b1+w), (b2,b2+w).
# In each pair choose two terms total. Put x and (r-x) mod 3 copies
# at the upper endpoints, x=0,1,2. For a common eight-term filler F,
# all three 12-selections project to zero when
# sum(F)+2*(b1+b2)+r*w=0. Their three site-count rows add to zero
# mod 3, but their divided carries sum to sum(F)+sum(rectangle).
# The two choices r=0,1 give precisely the two nonzero signed edge
# targets tested above. This obstruction is affine-invariant since
# sum(F)+sum(rectangle) has length 12.
print("first trade (core, opposite-corner pairs, filler multiplicities):", example)
```
