```python
import numpy as np
from fractions import Fraction
from collections import Counter

def cost(F, w, m):
    # Within each output, sort both |x| and m-|x| increasingly.
    # Their squared distance is the numerator of the reverse-pairing cost.
    offset = (m + 1) * F
    gap = np.sort(offset + w, axis=1) - np.sort(offset + m - w, axis=1)
    return (gap * gap).sum(axis=1)

def stats(F, n):
    ids = np.arange(1 << n)
    w = np.array([x.bit_count() for x in range(1 << n)])
    N = cost(F, w, n)
    drop = []
    for i in range(n):
        lo = ids[(ids & (1 << i)) == 0]
        hi = lo + (1 << i)
        child = cost(F[:, lo], w[lo], n-1) + cost(F[:, hi], w[lo], n-1)
        drop.append(N - child)
    D = np.stack(drop, axis=1)
    W = 1 - 2*F
    for i in range(n):
        v = W.reshape(len(F), -1, 2, 1 << i)
        a, b = v[:, :, 0].copy(), v[:, :, 1].copy()
        v[:, :, 0], v[:, :, 1] = a+b, a-b
    d = ((W != 0) * w).max(axis=1)
    return N, D, d, W[:, 1 << np.arange(n)]

def profile(f, n):
    for i in [-1, *range(n)]:
        row = []
        for b in ([0] if i == -1 else [0,1]):
            h = [Counter(), Counter()]
            for x, bit in enumerate(f):
                if i < 0 or ((x >> i) & 1) == b:
                    h[bit][int(x).bit_count() - b] += 1
            row.append(tuple(tuple(c[k] for k in range(n + (i == -1))) for c in h))
        print("parent" if i == -1 else f"child i={i}", row)

def survey(label, n, batches, deficient=False):
    best = {}
    for tags, F in batches:
        N, D, deg, single = stats(F, n)
        total = D.sum(axis=1)
        for d in np.unique(deg):
            if d == 0 or (deficient and d == n):
                continue
            for aligned in [False, True]:
                sel = np.flatnonzero((deg == d) & ((single >= 0).all(axis=1) if aligned else True))
                if not len(sel):
                    continue
                val = int(total[sel].max())
                hits = sel[total[sel] == val]
                k = (int(d), aligned)
                j = hits[0]
                if k not in best or val > best[k][0]:
                    best[k] = [val, 0, int(tags[j]), int(N[j]), D[j].tolist(), F[j].copy()]
                if val == best[k][0]:
                    best[k][1] += len(hits)
    for (d,a),(v,c,t,N,ds,_) in sorted(best.items()):
        print(label,"degree",d,"aligned-only",a,"max Δ/d",Fraction(v,(1<<n)*d),
              "ties",c,"tag",hex(t),"B",Fraction(N,1<<n),"bit drops x 2^n",ds)
    k = max((k for k in best if not k[1]), key=lambda k: Fraction(best[k][0],k[0]))
    print(label, "layer counts of first unrestricted ratio maximizer; classes (+,-)")
    profile(best[k][-1],n)

def four():
    for t in range(0, 1<<16, 512):
        tags = np.arange(t,t+512)
        yield tags, (tags[:,None] >> np.arange(16)) & 1

survey("all four-bit deficient tables",4,four(),True)

def quintic():
    x = np.arange(1024)
    z = x >> 9
    y = (x & 511) ^ (511*z)
    hit = np.zeros(1024,dtype=bool)
    for a in range(9):
        S = sum(1 << ((a+j)%9) for j in range(5))
        hit |= (y & S) == (S ^ (1 << a))
    f = z ^ hit
    for t in range(0,1024,32):
        masks = np.arange(t,t+32)
        yield masks, f[masks[:,None] ^ x]

survey("cyclic quintic (input-reflection tags)",10,quintic())
```
