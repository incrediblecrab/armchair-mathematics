```python
from functools import lru_cache
from collections import Counter
import numpy as np

def experiment(m, expected_unresolved):
    N = 1 << m
    full = N - 1
    p = np.arange(N)[:, None]
    h = np.arange(N)[None, :]
    B = np.zeros((N, N), np.int16)
    C = B.copy()
    loss = np.full_like(B, -100)
    for j in range(m):
        own = (h >> j) & 1
        adv = ((p >> j) & 1) != own
        B += adv * (1 + own)
        C += (~adv) * (1 + own)
        loss = np.maximum(loss, 3*(B-3)-C)
    loss2 = np.maximum(loss, 3*(B-2)-C)
    fair, tight = loss <= 0, loss2 <= 0
    strength = fair.astype(np.uint8) + tight.astype(np.uint8)

    ids = np.arange(3**m, dtype=np.int32)
    H = [sum((((ids // 3**j) % 3 == i).astype(np.int32) << j)
             for j in range(m)) for i in range(3)]
    def packed(x):
        return int.from_bytes(np.packbits(x, bitorder='little').tobytes(), 'little')
    def histories(x, i):
        return [packed(r[H[i]]) for r in x]
    f0,f1,f2 = [histories(fair,i) for i in range(3)]
    t0,t1,t2 = [histories(tight,i) for i in range(3)]

    unresolved = []
    for a in range(N):
        for b in range(a,N):
            if (full ^ (a|b)).bit_count() < 2:
                continue
            both, one = a & b, a ^ b
            pair = t0[a] & t1[b]
            either = (f0[a] & t1[b]) | (t0[a] & f1[b])
            for c in range(b,N):
                if ((full ^ (a|b|c)).bit_count() >= 2 and
                    ((both & ~c) | (one & c)).bit_count() >= 2 and
                    not (pair & f2[c] or either & t2[c])):
                    unresolved.append((a,b,c))
    assert len(unresolved) == expected_unresolved
    print("m", m, "reconstructed sign-screen residual", len(unresolved), flush=True)

    # Allow the allocation to depend on *all magnitudes in one row*. For the
    # other two rows it must work uniformly on their entire magnitude boxes.
    # Condition on the flexible agent's ownership mask and optimize over
    # partitions of its complement. Strength sum 4 means both others are
    # tight; 3 means both are fair and one is tight.
    order = np.argsort(H[0], kind='stable')
    starts = np.searchsorted(H[0][order], np.arange(N))
    V1, V2 = (strength[:,H[i][order]] for i in (1,2))
    @lru_cache(12000)
    def partners(b,c):
        assert b <= c
        s = np.maximum.reduceat(V1[b]+V2[c], starts)
        return np.flatnonzero(s == 4), np.flatnonzero(s == 3)

    # Compute bitsets over the 3^m magnitude vectors in the flexible row.
    # Coordinate j is the jth base-three digit (0,1,2 represent 1,2,3).
    mag = np.arange(1,4, dtype=np.int8)[:,None]
    @lru_cache(600)
    def prefix(j,p,h):
        if j == 0:
            return np.array([0],np.int8), np.array([0],np.int8), np.array([True])
        pos, own = p >> (j-1), h >> (j-1)
        low = (1 << (j-1))-1
        d,r,f = prefix(j-1,p&low,h&low)
        v = mag if pos else -mag
        dn = d + (1-3*own)*v
        rn = np.maximum(r, (1-2*own)*v)
        fn = f & (dn <= 3*rn)
        return dn.ravel(), rn.ravel(), fn.ravel()

    @lru_cache(12000)
    def exact(p,h):
        d,r,f = prefix(m,p,h)
        ff, tt = packed(f), packed(f & (d <= 2*r))
        assert (ff == universe) == bool(fair[p,h])
        assert (tt == universe) == bool(tight[p,h])
        return ff, tt

    universe = (1 << (3**m))-1
    def cover(p,b,c):
        hs, ts = partners(b,c)
        if not (len(hs) or len(ts)):
            return False
        # Order the candidate certificates by worst-case slack. This changes
        # only the speed of the exact union, never its result.
        candidates = np.concatenate((hs,ts))
        order = np.argsort(np.concatenate((loss[p,hs],loss2[p,ts])), kind='stable')
        covered = 0
        for k in order:
            covered |= exact(p,int(candidates[k]))[int(k >= len(hs))]
            if covered == universe:
                return True
        return False

    resolved = Counter()
    residual = []
    for a,b,c in unresolved:
        options = dict.fromkeys(((a,b,c),(b,a,c),(c,a,b)))
        for t,(x,y,z) in enumerate(options):
            if cover(x,y,z):
                resolved[t+1] += 1
                break
        else:
            residual.append((a,b,c))
    def weight(abc):
        return (1,3,6)[len(set(abc))-1]
    labeled = sum(map(weight,residual))
    print("m",m,"newly covered canonical",len(unresolved)-len(residual),
          "by successful flexible-row trial",dict(resolved),
          "still unresolved canonical/labeled",len(residual),labeled,
          "first residual positive-bit rows",residual[:15],
          "exact row-mask evaluations",exact.cache_info().misses,flush=True)
    if residual:
        hist = Counter(((full ^ (a|b|c)).bit_count(),
                        ((a&b&~c)|((a^b)&c)).bit_count()) for a,b,c in residual)
        print("remaining (#chores,#contested)",sorted(hist.items()),flush=True)
    prefix.cache_clear()
    exact.cache_clear()
    partners.cache_clear()

for m,left in ((7,453),(8,6086),(9,60757)):
    experiment(m,left)
```
