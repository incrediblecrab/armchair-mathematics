```python
import math
import random
import numpy as np

n = 19
N = 1 << n
bound = math.comb(n, 8)
assert bound == 75582

def subset_sums(weights):
    s = np.zeros(N, dtype=np.int32)
    for i, w in enumerate(weights):
        b = 1 << i
        s[b:2*b] = s[:b] + w
    return s

def intervals(L, a, delta):
    w = subset_sums([L+i-9 for i in range(n)])
    v = subset_sums([L+(a*i % n)-9 for i in range(n)])
    g = np.minimum(w, v-delta)
    pred = np.full(N, -10000, dtype=np.int32)
    for i in range(n):
        b = 1 << i
        p = pred.reshape(-1, 2*b)[:, b:]
        np.maximum(p, g.reshape(-1, 2*b)[:, :b], out=p)
    lo = np.maximum(1, pred[1:]+1)
    stop = g[1:]+1
    assert np.all(lo < stop)
    return lo, stop

def runs(qs):
    qs = list(map(int, qs))
    if not qs:
        return "-"
    ans = []
    start = end = qs[0]
    for q in qs[1:] + [None]:
        if q == end+1:
            end = q
        else:
            ans.append(str(start) if start == end else f"{start}:{end}")
            start = end = q
    return ",".join(ans)

def as_mask(S):
    return sum(1 << i for i in S)

witnesses = [
    as_mask([0,1,18,3,16,5,14,7,12]),
    as_mask(range(1,19,2)),
    as_mask(range(2,19,2)),
    as_mask(range(9)),
    as_mask(range(10,19)),
]
rng = random.Random(1908)
for _ in range(48):
    half = rng.sample(range(1,10), 4)
    witnesses.append(as_mask([0] + half + [19-i for i in half]))
for _ in range(80):
    witnesses.append(as_mask(rng.sample(range(19), 9)))
witnesses = list(dict.fromkeys(witnesses))

tested = over = excluded = 0
for L in (32,48,64):
    for a in (7,18):
        for delta in (-8,0,8):
            lo, stop = intervals(L, a, delta)
            width = int(stop.max()) + 1
            counts = np.cumsum(np.bincount(lo, minlength=width) -
                               np.bincount(stop, minlength=width))
            assert counts[0] == counts[-1] == 0
            qs = np.flatnonzero(counts > bound)
            orig = len(qs)
            tested += width-2
            over += orig
            cert = []
            for S in witnesses:
                if not len(qs):
                    break
                coords = [i for i in range(n) if (S >> i) & 1]
                assert len(coords) == 9
                weights = [0]*n
                for j,i in enumerate(coords):
                    weights[i] = 1 << j
                base = subset_sums(weights)[1:] * width
                h = (np.bincount(base+lo, minlength=512*width) -
                     np.bincount(base+stop, minlength=512*width))
                trace_counts = h.reshape(512,width).cumsum(axis=1)[:,qs]
                assert np.array_equal(trace_counts.sum(axis=0), counts[qs])
                minima = trace_counts.min(axis=0)
                hit = minima > 0
                if hit.any():
                    cert.append((S, runs(qs[hit]), int(minima[hit].min())))
                    qs = qs[~hit]
            excluded += orig-len(qs)
            print((L,a,delta), "max", int(counts.max()),
                  "at", runs(np.flatnonzero(counts == counts.max())),
                  "over", orig, "cert(mask,q-range,min-trace-count)", cert,
                  "remaining", runs(qs), flush=True)
print("TOTAL nonempty positive quotas, over-bound, shattered, unresolved:",
      tested, over, excluded, over-excluded)
```
