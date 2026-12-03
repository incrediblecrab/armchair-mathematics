```python
from itertools import combinations
from math import comb
import numpy as np

def scan(n, d):
    k, N = d + 1, 1 << n
    full = N - 1
    bound = comb(n, d)
    rank = [x.bit_count() for x in range(N)]
    layer = [[x for x in range(N) if rank[x] == j] for j in range(n + 1)]
    reverse = [int(f"{x:0{n}b}"[::-1], 2) for x in range(N)]
    revlayer = [sorted(L, key=reverse.__getitem__) for L in layer]
    probes = layer[k]
    ts = np.empty((len(probes), 1 << k), dtype=np.int32)
    lo = np.zeros((len(probes), n-k+1), dtype=np.int32)
    hi = np.zeros_like(lo)
    for i, s in enumerate(probes):
        inside = [1 << j for j in range(n) if s >> j & 1]
        outside = [1 << j for j in range(n) if not s >> j & 1]
        t = [0]
        for x in inside:
            t += [u | x for u in t]
        ts[i] = t
        for j in range(1, len(outside)+1):
            lo[i,j] = lo[i,j-1] | outside[j-1]
            hi[i,j] = hi[i,j-1] | outside[-j]
    trank = np.array([t.bit_count() for t in range(1 << k)])
    upper, lower, reversepos = {}, {}, {}
    for j in range(1, n):
        need = j - trank
        valid = (need >= 0) & (need <= n-k)
        ix = np.clip(need, 0, n-k)
        pos = np.full(N+1, len(layer[j])+1, dtype=np.int16)
        pos[layer[j]] = np.arange(1, len(layer[j])+1)
        upper[j] = pos[np.where(valid, ts | lo[:,ix], N)]
        lower[j] = np.where(valid, ts | hi[:,ix], N)
        pos[revlayer[j]] = np.arange(1, len(layer[j])+1)
        reversepos[j] = pos[lower[j]]

    # Each record is (size, h, r, upper cutoff, reverse lower cutoff, retained lower count).
    best = (-1,)
    balanced = (-1,)
    pairs = cuts = initially_over = feasible_over = 0
    sample = np.unique(np.linspace(0, len(probes)-1, 25, dtype=int))
    for h in range(2, n):
        H = len(layer[h])
        pos = np.zeros(N, dtype=np.int16)
        pos[layer[h]] = np.arange(1,H+1)
        cap = comb(h+d,h)-1 if h >= k and h+d <= n else H
        for r in range(1,h):
            pairs += 1
            R = len(layer[r])
            # birth(L) is the first ordinary upper cutoff whose shadow contains L.
            birth = np.full(N+1, H+1, dtype=np.int16)
            for x in layer[r]:
                y = x
                for _ in range(h-r):
                    z = full ^ y
                    y |= z & -z
                birth[x] = pos[y]
            ordered = birth[revlayer[r]]
            cross = birth[lower[r]]
            # The largest-coordinate r-fill minimizes reverse position AND maximizes
            # birth among compatible lower fills. Thus this same fill tests both conditions.
            u, v = upper[h], reversepos[r]
            us, vs, cs = u[sample], v[sample], cross[sample]
            def cutoff(a, U, V, C):
                req = np.where(U <= a, 0, np.where(C > a, V, R+1))
                return min(R, int(req.max(axis=1).min())-1)
            for a in range(1, cap+1):
                cuts += 1
                raw = int(np.count_nonzero(ordered > a))
                initially_over += bool(raw and a+raw > bound)
                if not raw:
                    continue
                def useful(b):
                    total = a+b
                    return b and (total > bound or total > best[0] or
                        (20*min(a,b) >= bound and total > balanced[0]))
                if not useful(raw):
                    continue
                short = cutoff(a, us, vs, cs)
                if short < 0:
                    break  # the upper prefix already shatters a sampled probe
                if not useful(int(np.count_nonzero(ordered[:short] > a))):
                    continue
                limit = cutoff(a, u, v, cross)
                if limit < 0:
                    break
                b = int(np.count_nonzero(ordered[:limit] > a))
                if not b:
                    continue
                rec = (a+b,h,r,a,limit,b)
                if rec[0] > best[0]:
                    best = rec
                if 20*min(a,b) >= bound and rec[0] > balanced[0]:
                    balanced = rec
                if rec[0] > bound:
                    F = layer[h][:a] + [x for x in revlayer[r][:limit] if birth[x] > a]
                    assert len(F) == rec[0]
                    assert all(not (x != y and x & y == x) for x in F for y in F)
                    assert all(len({x & s for x in F}) < 1 << k for s in probes)
                    feasible_over += 1
                    if feasible_over == 1:
                        print("VERIFIED COUNTEREXAMPLE", n,d,rec, flush=True)
    print("n,d,bound", (n,d,bound), "rank_pairs,visited_upper_cuts,raw_over,valid_over",
          (pairs,cuts,initially_over,feasible_over), "best", best,
          "excess", best[0]-bound, "best_both_layers_at_least_bound/20", balanced, flush=True)

for n,d in [(10,4),(11,4),(12,4),(12,5),(13,4),(13,5)]:
    scan(n,d)
```
