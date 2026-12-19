```python
from math import comb, isqrt
from collections import Counter
import numpy as np

n, N = 8277, 8274
zero = {2069*i+u for i in range(5) for u in (0,1)}
for q in (4133,4129,4127):
    for a in range(3):
        zero.update(range(a*q, a*q+n-2*q+1))
def prime(q):
    return q >= 2 and all(q % i for i in range(2,isqrt(q)+1))
rows = []
for a in (1,2):
    for q in range((N-1750+a-1)//a, N//a+1):
        if prime(q):
            r = N-a*q
            rows.append((q,a,r,[(b*q,b*q+r+4) for b in range(a+1)]))

unit = sum(1 << (16*t) for t in range(4))
high = unit << 15
def pack(v):
    return sum(int(x) << (16*t) for t,x in enumerate(v))
def subset_sums(cols,q):
    out = np.empty(1 << len(cols), dtype=np.uint64)
    out[0] = 0
    for i,c in enumerate(cols):
        size = 1 << i
        s = out[:size] + np.uint64(pack(c))
        red = ((s + np.uint64(unit*(32768-q))) & np.uint64(high)) >> np.uint64(15)
        out[size:2*size] = s - red*np.uint64(q)
    return out

def only_zero(q,a,r,free):
    c = [1]
    for j in range(1,r+1):
        c.append(-c[-1]*(r+1-j)*pow(j,-1,q) % q)
    cols = []
    for k in free:
        b,j = divmod(k,q)
        w = (-1)**b*comb(a,b)
        cols.append(tuple(w*c[j-t]%q if 0 <= j-t <= r else 0 for t in range(4)))
    mid = len(cols)//2
    left = subset_sums(cols[:mid],q)
    if np.count_nonzero(left==0) > 1:
        return False
    left.sort()
    right = subset_sums([tuple(-x%q for x in v) for v in cols[mid:]],q)
    for start in range(1,len(right),65536):
        v = right[start:start+65536]
        ix = np.searchsorted(left,v)
        ix = np.minimum(ix,len(left)-1)
        if np.any(left[ix] == v):
            return False
    return True

steps, fails = [], []
skip = set()
while True:
    pref = [0]
    for k in range(n+1):
        pref.append(pref[-1] + (k not in zero))
    ready = []
    for q,a,r,bands in rows:
        cnt = sum(pref[v]-pref[u] for u,v in bands)
        if cnt and (q,cnt) not in skip:
            ready.append((cnt,-q,a,r,bands))
    if not ready:
        break
    cnt,mq,a,r,bands = min(ready)
    if cnt > 38:
        print("next lightest rows:", [(c,-q) for c,q,*_ in sorted(ready)[:10]])
        break
    q = -mq
    free = [k for u,v in bands for k in range(u,v) if k not in zero]
    assert len(set(free)) == len(free) == cnt
    if only_zero(q,a,r,free):
        zero.update(free)
        steps.append((q,cnt))
    else:
        fails.append((q,cnt))
        skip.add((q,cnt))
    if (len(steps)+len(fails))%25 == 0:
        print("processed",len(steps),"unique-zero rows;",len(fails),"deferred;",len(zero),"zero layers",flush=True)

from itertools import groupby
def runs(ks):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(sorted(ks)),lambda z:z[1]-z[0])
            for v in [[k for _,k in g]]]
print("successful rows:",steps)
print("deferred rows:",fails)
print("certified zero blocks:",runs(zero))
```
