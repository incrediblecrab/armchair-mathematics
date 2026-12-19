```python
from math import gcd, isqrt
from time import monotonic
import numpy as np

FIRST, LIMIT, BLOCK = 1, 1_000_000, 20_000
BASE = 1_000_001

def certificate(a, q):
    return [(j, isqrt(n)) for j in range(57)
            if (n := a + j*q) >= 0 and isqrt(n)**2 == n]

def pair_block(lo, hi):
    keys, indices, gaps = [], [], []
    for d in range(1, 6):
        for b in range(1, isqrt(d*hi - 1) + 1):
            # bc=dq gives q=step*t, c=coef*t. Require c>b and c=b mod 2.
            g = gcd(b, d)
            step, coef = b//g, d//g
            first = max((lo + step - 1)//step, b//coef + 1)
            last = hi//step
            if coef % 2:
                first += (b - first) % 2
                stride = 2
            elif b % 2:
                continue
            else:
                stride = 1
            if first > last:
                continue
            t = np.arange(first, last + 1, stride, dtype=np.int64)
            q = step*t
            u = (coef*t - b)//2
            i, r = np.divmod(u*u, q)
            keys.append(q*BASE + r)
            indices.append(i)
            gaps.append(np.full(t.size, d, dtype=np.int8))
    k, i, d = map(np.concatenate, (keys, indices, gaps))
    order = np.lexsort((i, k))
    return k[order], i[order], d[order]

def search():
    bench = certificate(1, 24)
    assert len(bench) == 12
    print("benchmark (index,root):", bench, flush=True)
    hist = [0]*58
    pairs = 0
    best = -1
    example = None
    t0 = monotonic()
    for lo in range(FIRST, LIMIT + 1, BLOCK):
        hi = min(lo + BLOCK - 1, LIMIT)
        k, i, d = pair_block(lo, hi)
        pairs += len(k)

        # Four contained pairs have left endpoints in a span <=55.
        # Every participating pair therefore belongs to some consecutive
        # quartet of records of the same key with this property.
        quartet = (k[3:] == k[:-3]) & (i[3:] - i[:-3] <= 55)
        keep = np.zeros(len(k), dtype=bool)
        for j in range(4):
            keep[j:j+len(quartet)] |= quartet
        k, i, d = k[keep], i[keep], d[keep]
        cuts = np.r_[0, np.flatnonzero(k[1:] != k[:-1]) + 1, len(k)]
        for left, right in zip(cuts[:-1], cuts[1:]):
            if right == left:
                continue
            q, r = divmod(int(k[left]), BASE)
            events = []
            for p, gap in zip(i[left:right].tolist(), d[left:right].tolist()):
                # Starts containing both endpoints: [p+gap-56, p].
                short = int(gap <= 4)
                events.extend(((p+gap-56, 1, short), (p+1, -1, -short)))
            events.sort()
            active = short = 0
            prev = events[0][0]
            runs = []
            for x, da, ds in events:
                if x > prev and active >= 4 and short > 0:
                    if runs and runs[-1][1] == prev:
                        runs[-1] = (runs[-1][0], x)
                    else:
                        runs.append((prev, x))
                active += da
                short += ds
                prev = x

            for start, stop in runs:
                a = r + start*q
                w = stop - start
                flags = [n >= 0 and isqrt(n)**2 == n
                         for n in range(a, a+(w+56)*q, q)]
                count = sum(flags[:57])
                for j in range(w):
                    hist[count] += 1
                    if count > best:
                        best = count
                        example = (a+j*q, q, 57, certificate(a+j*q, q))
                        assert len(example[3]) == count
                    if count >= 13:
                        print("HIT (a,q,N,index-root certificate):", example)
                        return
                    if j+1 < w:
                        count += flags[j+57] - flags[j]

        if hi % 100_000 == 0:
            print("through", hi, "pairs", pairs, "eligible windows", sum(hist),
                  "best", best, "seconds", round(monotonic()-t0, 1), flush=True)
        if monotonic()-t0 > 235 and hi < LIMIT:
            break

    print("completed inclusive q range:", FIRST, hi)
    print("positive-root pairs with gap 1..5:", pairs)
    print("eligible-window histogram (square count: windows):",
          {j: n for j, n in enumerate(hist) if n})
    print("best (a,q,N,index-root certificate):", example)
    print("next q:", hi+1 if hi < LIMIT else None)

search()
```
