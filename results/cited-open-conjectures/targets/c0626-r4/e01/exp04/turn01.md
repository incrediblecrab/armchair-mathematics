```python
from itertools import product
from collections import Counter
from math import comb
import numpy as np

q = 9
b = (1, 1, -1, -1, -1)
c = (-1, 1, 1, -1, -1)
D = 5*(q-1) + 1
length = 5*q + D - 1
budget = 12*(q-1) - length

def capacities(k, rem, prefix=()):
    if k == 1:
        if 0 <= rem < q:
            yield prefix + (q-1-rem,)
        return
    for d in range(max(0, rem-(k-1)*(q-1)), min(rem, q-1)+1):
        yield from capacities(k-1, rem-d, prefix+(q-1-d,))

# Columns: alpha_1..5, beta_1..5, v, w.
M = np.array(list(capacities(12, budget)), dtype=np.int16)
expected = sum((-1)**i * comb(12,i) * comb(budget-i*q+11,11)
               for i in range(budget//q+1))
assert len(M) == expected and np.all(M.sum(axis=1) == length)
print("q, D, length, multiplicity vectors:", q, D, length, len(M), flush=True)

def branches(q, s, t):
    u = tuple(s*x+t*y for x,y in zip(b,c))
    choices = [[z for z in range(-2,3) if abs(x-q*z) < q] for x in u]
    for h in product(*choices):
        H = sum(h)
        if (5-H)%2:
            continue
        j = (5-H)//2
        if not 1 <= j <= 5:
            continue
        d = tuple(x-q*z for x,z in zip(u,h))
        # Minimal positive and negative basis counts, then add opposite pairs.
        p = tuple(max(0,-x) for x in d)
        n = tuple(max(0,x) for x in d)
        pairs = j*q-s-t-sum(n)
        if pairs < 0:
            continue
        assert sum(p)+sum(n)+s+t+2*pairs == 5*q
        assert all((x-y+z)%q == 0 for x,y,z in zip(p,n,u))
        yield np.array(p, dtype=np.int16), np.array(n, dtype=np.int16), pairs

hist = Counter()
for m in range(1,2*q-1):
    previous = len(M)
    example = M[0].tolist()
    for s in range(max(0,m-q+1), min(q-1,m)+1):
        t = m-s
        if not len(M):
            break
        for p,n,r in branches(q,s,t):
            ia = M[:,:5] - p
            ib = M[:,5:10] - n
            avail = np.minimum(ia,ib)
            ok = ((M[:,10]>=s) & (M[:,11]>=t) &
                  (avail.min(axis=1)>=0) & (avail.sum(axis=1)>=r))
            if ok.any():
                M = M[~ok]
                if not len(M):
                    break
    hist[m] = previous-len(M)
    print("minimum s+t:", m, "covered:", hist[m], "remaining:", len(M), flush=True)
    if not len(M):
        print("example attaining largest minimum:", example)
        break
if len(M):
    print("candidate:", M[0].tolist())
assert sum(hist.values()) + len(M) == expected
```
