```python
from itertools import product
from functools import cache
import numpy as np

def certify(n, k, ell, params, best):
    p, s, a, b, c = params
    d = [a]*p + [b]*(n-p-s) + [c]*s

    # Rebuild from exact allowed-walk endpoint sets, without suffix minima.
    allowed = [{j for j in range(i+d[i], n)} for i in range(n)]
    ends = [{i} for i in range(n)]
    for _ in range(k-1):
        ends = [set().union(*(ends[j] for j in row)) for row in allowed]
    red = [{j for j in row if j < min(ends[i], default=n)}
           for i, row in enumerate(allowed)]
    walks = [{i} for i in range(n)]
    for _ in range(k-1):
        walks = [set().union(*(walks[j] for j in row)) for row in red]
    closures = sum(len(red[i] & walks[i]) for i in range(n))
    assert closures == 0

    # Count embeddings by choosing the next extremal vertex directly.
    @cache
    def count(lo, hi, left, t):
        if hi-lo+1 < t:
            return 0
        if t == 1:
            return 1
        if left:
            return sum(count(lo+1, j, False, t-1)
                       for j in range(lo+t-1, hi+1) if j not in red[lo])
        return sum(count(i, hi-1, True, t-1)
                   for i in range(lo, hi-t+2) if hi not in red[i])

    def total(t):
        return sum(count(i, n-1, True, t) for i in range(n))
    counts = {t: total(t) for t in sorted({ell, best, best+1})}
    assert counts[best] > 0 and counts[best+1] == 0
    return dict(red_edges=sum(map(len, red)), red_closures=closures,
                blue_AP_embedding_counts=counts)

def search(k, ell, n):
    assert n == ((2*k-1)*(ell-1)+1)//2
    triples = np.array(list(product(range(1, ell+2), repeat=3)), dtype=np.int16)
    m = len(triples)
    x = np.arange(n, dtype=np.int16)
    bits = np.left_shift(np.uint64(1), x.astype(np.uint64))
    zero = np.uint64(0)
    hist = np.zeros(n+1, dtype=np.int64)
    hits = violations = 0
    records = {}
    equal = triples[:,0] == triples[:,2]
    groups = {"all": np.arange(m), "unequal_ends": np.flatnonzero(~equal),
              "equal_ends": np.flatnonzero(equal),
              "constant": np.flatnonzero(equal & (triples[:,0] == triples[:,1]))}

    for p, s in product(range(1, ell+1), repeat=2):
        zone = np.where(x < p, 0, np.where(x >= n-s, 2, 1))
        lo = np.minimum(n, x + triples[:, zone])
        end = np.broadcast_to(np.arange(n+1, dtype=np.int16), (m, n+1)).copy()
        for _ in range(k-1):
            suffix = np.minimum.accumulate(end[:, ::-1], axis=1)[:, ::-1]
            end[:, :n] = np.take_along_axis(suffix, lo, axis=1)
        red = (x >= lo[:,:,None]) & (x < end[:,:n,None])

        # Independent Boolean-power check on the actual red edges, for every tuple.
        rows = np.bitwise_or.reduce(np.where(red, bits, zero), axis=2)
        reach = rows
        for _ in range(k-2):
            reach = np.bitwise_or.reduce(np.where(red, reach[:,None,:], zero), axis=2)
        violations += int(np.count_nonzero(np.any(rows & reach, axis=1)))

        # L and R start at the left and right endpoint, respectively.
        # Only L counts as the initial orientation of the paper's AP.
        L = R = np.ones((m,n), dtype=np.uint8)
        longest = np.ones(m, dtype=np.uint8)
        for width in range(1, n):
            blue = ~red.diagonal(width, axis1=1, axis2=2)
            drop_right, drop_left = L[:,:-1], R[:,1:]
            L = np.maximum(drop_right, np.where(blue, 1+drop_left, 1))
            R = np.maximum(drop_left, np.where(blue, 1+drop_right, 1))
            longest = np.maximum(longest, L[:,-1])

        hist += np.bincount(longest, minlength=n+1)
        hits += int(np.count_nonzero(longest < ell))
        for name, ids in groups.items():
            idx = ids[np.argmin(longest[ids])]
            record = (int(longest[idx]), (p, s, *map(int, triples[idx])))
            if name not in records or record < records[name]:
                records[name] = record

    assert hist.sum() == ell**2 * (ell+1)**3 and violations == 0
    best, params = records["all"]
    print(f"(k,ell,N)={(k,ell,n)} tuples={int(hist.sum())} hits={hits}"
          f" tuples_with_red_closure={violations}", flush=True)
    print("minimum longest blue AP and (prefix,suffix,a,b,c):", records)
    print("longest blue AP histogram:", {i:int(v) for i,v in enumerate(hist) if v})
    print("independent certificate for overall minimizer:",
          certify(n, k, ell, params, best), flush=True)

for case in [(4,7,21), (5,8,32), (6,9,44)]:
    search(*case)
```
