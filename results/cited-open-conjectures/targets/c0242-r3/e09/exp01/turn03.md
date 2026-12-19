```python
from math import comb, isqrt
from itertools import groupby
from time import monotonic
import numpy as np

n, N = 8277, 8274
zero = set()
for u,v in [(0,131),(2069,2070),(4073,4204),(6207,6208),(8146,8277)]:
    zero.update(range(u,v+1))

U = np.uint64
unit = sum(1 << (16*t) for t in range(4))
high = U(unit << 15)
def pack(col):
    return sum(int(x) << (16*t) for t,x in enumerate(col))

def add(x,y,q):
    s = x + U(y)
    return s - (((s + U(unit*(32768-q))) & high) >> U(15))*U(q)

def table(cols,q):
    out = np.empty(1 << len(cols), dtype=np.uint64)
    out[0] = 0
    for j,c in enumerate(cols):
        m = 1 << j
        for i in range(0,m,65536):
            h = min(m,i+65536)
            out[m+i:m+h] = add(out[i:h],c,q)
    return out

def chunks(cols,q):
    j = min(16,len(cols))
    lo,hi = table(cols[:j],q),table(cols[j:],q)
    for i,c in enumerate(hi):
        yield i << j,add(lo,c,q)

def project(q,a,r,free):
    c = [1]
    for j in range(1,r+1):
        c.append(-c[-1]*(r+1-j)*pow(j,-1,q) % q)
    vec = []
    for k in free:
        b,j = divmod(k,q)
        w = (-1)**b*comb(a,b)
        vec.append(tuple(w*c[j-t]%q if 0 <= j-t <= r else 0 for t in range(4)))
    m = len(free)//2
    lc = [pack(v) for v in vec[:m]]
    rc = [pack(tuple(-x%q for x in v)) for v in vec[m:]]
    left = table(lc,q)
    left.sort()
    right_union, count = 0,0
    hitkeys = set()
    for base,v in chunks(rc,q):
        # Sorting each query batch keeps accesses to the large table monotone.
        order = np.argsort(v)
        z = v[order]
        pos = np.searchsorted(left,z)
        ok = (pos < len(left)) & (left[np.minimum(pos,len(left)-1)] == z)
        if ok.any():
            keys = z[ok]
            count += int(np.sum(np.searchsorted(left,keys,side='right')-pos[ok]))
            right_union |= base | int(np.bitwise_or.reduce(order[ok]))
            hitkeys.update(map(int,keys))
    del left
    assert count >= 1
    if count == 1:
        return set(free),count
    keys = np.array(sorted(hitkeys),dtype=np.uint64)
    left_union = 0
    for base,v in chunks(lc,q):
        ix = np.minimum(np.searchsorted(keys,v),len(keys)-1)
        hits = np.flatnonzero(keys[ix] == v)
        if hits.size:
            left_union |= base | int(np.bitwise_or.reduce(hits))
    mask = left_union | (right_union << m)
    return {k for i,k in enumerate(free) if not (mask >> i)&1},count

rows = []
for a in (1,2):
    for q in range((N-1750+a-1)//a,N//a+1):
        if all(q%i for i in range(2,isqrt(q)+1)):
            r = N-a*q
            rows.append((q,a,r,[(b*q,b*q+r+4) for b in range(a+1)]))

start = monotonic()
seen,steps = set(),[]
while monotonic()-start < 215:
    pref = [0]
    for k in range(n+1):
        pref.append(pref[-1]+(k not in zero))
    ready = []
    for q,a,r,bands in rows:
        cnt = sum(pref[v]-pref[u] for u,v in bands)
        if cnt and (q,cnt) not in seen:
            ready.append((cnt,-q,a,r,bands))
    if not ready:
        break
    cnt,mq,a,r,bands = min(ready)
    if cnt > 48:
        print("next lightest:", [(c,-q) for c,q,*_ in sorted(ready)[:10]])
        break
    q = -mq
    free = [k for u,v in bands for k in range(u,v) if k not in zero]
    assert len(set(free)) == len(free) == cnt
    forced,count = project(q,a,r,free)
    zero.update(forced)
    seen.add((q,cnt))
    steps.append((q,cnt,count,len(forced)))
    if cnt >= 40 or len(steps)%25 == 0:
        print("step (prime,free,models,forced)",steps[-1],"total zero",len(zero),flush=True)

def runs(ks):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(sorted(ks)),lambda z:z[1]-z[0])
            for v in [[k for _,k in g]]]
print("steps:",steps)
print("certified zero blocks:",runs(zero))
```
