```python
from collections import Counter
from itertools import product
from math import gcd

seeds = [((0, 1, 3), (2, 4, 6)), ((0, 1, 2), (4, 5, 6))]

def root_histogram(A, C, k):
    # Witness bit a*k+b denotes the block translated by (a,b).
    allbits = (1 << (11*k)) - 1
    choices = []
    for i in A + C:
        full = sum(((1 << k)-1) << (a*k) for a in range(11)
                   if (i-a) % 11 in A)
        marked = sum(1 << (a*k) for a in range(11) if (i-a) % 11 in C)
        row = [(allbits, 0, 0)]
        for b in (range(k) if i in A else (0,)):
            row.append((full | (marked << b), 1, 0))
        if i in A and k >= 2:
            row.append((full, 0, 1))
        choices.append(row)
    hist = Counter()
    for states in product(*choices):
        mask, singles, stars = allbits, 0, 0
        for w, s, j in states:
            mask &= w
            singles += s
            stars += j
        assert mask & 1
        hist[mask, singles, stars] += 1
    return hist

def weights(hist, k, r):
    q = (1 << r) - 1
    y = (1 << (r*k)) - 1 - k*q
    coeff = {(s,j): q**s * y**j for s in range(7) for j in range(4)}
    out = Counter()
    for (p,s,j), count in hist.items():
        out[p] += count * coeff[s,j]
    assert sum(out.values()) == 1 << (r*(3*k+3))
    return out

def shift(mask, a, b, k):
    cols = (1 << k) - 1
    out = 0
    for i in range(11):
        row = (mask >> (i*k)) & cols
        row = ((row << b) | (row >> (k-b))) & cols
        out |= row << (((i+a) % 11)*k)
    return out

def exact_small(root, k):
    global_weights = {}
    for p,w in root.items():
        for a,b in product(range(11), range(k)):
            t = shift(p,a,b,k)
            assert global_weights.setdefault(t,w) == w
    M = [(p,p.bit_count(),w) for p,w in global_weights.items()]
    peaks = {}
    for p in root:  # Every anchor translates to one containing witness zero.
        m = p.bit_count()
        if m < 2:
            continue
        pool = sum(w for t,h,w in M if h >= m and t & p)
        if m not in peaks or pool > peaks[m][0]:
            peaks[m] = (pool,p)
    return len(M), sum(global_weights.values()), peaks

for seed,(A,C) in enumerate(seeds,1):
    for k in [2, *[i for i in range(3,14) if gcd(i,11)==1], 1]:
        hist = root_histogram(A,C,k)
        unresolved = {}
        for r in range(1,8):
            root = weights(hist,k,r)
            target = 1 << (r*(3*k+3))
            if k <= 2:
                nm, nh, peaks = exact_small(root,k)
                peak,m,p = max((v,m,p) for m,(v,p) in peaks.items() if m >= 3)
                print("exact pools",seed,k,r,"target",target,"m=2",peaks[2][0]
                      if 2 in peaks else None,"m>=3",(peak,m,hex(p)),
                      "masks",nm,"eligible holes",nh,flush=True)
            else:
                bysize = Counter()
                for p,w in root.items():
                    bysize[p.bit_count()] += w
                # A minimum-m anchor has m blocks. Each contains at most this
                # many eligible holes; overlaps are not yet subtracted.
                bad = [m for m in sorted(bysize) if m >= 3 and
                       m*sum(w for h,w in bysize.items() if h >= m) > target]
                if bad:
                    unresolved[r] = bad
        if k > 2:
            print("coarse exceptions (r: minimum mask sizes)",seed,k,unresolved,
                  flush=True)
```
