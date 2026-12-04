```python
from bisect import bisect_left
from collections import Counter
from itertools import product
from math import comb, isqrt
from hashlib import sha256
import base64, zlib, shutil, importlib.util, time
import numpy as np

n, last = 8205, 4098
ends = [n-p for p in range(n, 4102, -1)
        if all(p % q for q in range(2, isqrt(p)+1))]
assert ends == sorted(ends) and ends[-1] == 4094
B, H = [1], [0]
for k in range(1, last+1):
    B.append(-B[-1]*(n-k+1)//k)
    H.append(B[k]*k*(n-k)//(n*(n-1)))
assert all(H[k] == (-1)**k*comb(n-2,k-1) for k in (1, 15, 4094, 4098))

def sums(c):
    v = np.zeros(1, np.int32)
    for x in c:
        v = np.concatenate((v-x, v, v+x))
    return v

def digits(ids, d):
    ids = ids.copy()
    out = np.empty((len(ids),d), np.int8)
    for i in range(d):
        out[:,i] = ids%3-1
        ids //= 3
    return out

def join(S, t, r):
    p = n-r
    width = S.shape[1]
    d = r-t+1-width
    assert d >= 0
    a = min(range(d+1), key=lambda h: max(len(S)*3**h, 3**(d-h)))
    if max(len(S)*3**a, 3**(d-a)) > 180000:
        return None
    # r is even. Lucas and reflection in row r give B[r-k], H[r-k] mod p.
    c, h = (np.array([row[i]%p for i in range(r-t,-1,-1)], np.int32)
            for row in (B,H))
    m = width+a
    x = (S@c[:width])[:,None] + sums(c[width:m])
    y = (S@h[:width])[:,None] + sums(h[width:m])
    targets = (((-x)%p)*p + ((-y)%p)).ravel()
    keys = (sums(c[m:])%p)*p + (sums(h[m:])%p)
    order = np.argsort(keys)
    keys = keys[order]
    lo = keys.searchsorted(targets)
    hi = keys.searchsorted(targets, side="right")
    count = hi-lo
    total = int(count.sum())
    if total > 12000:
        return None
    if not total:
        return np.empty((0,r-t+1), np.int8)
    good = np.flatnonzero(count)
    copies = count[good]
    i = np.repeat(good, copies)
    start = np.repeat(np.cumsum(copies)-copies, copies)
    j = order[lo[i]+np.arange(total)-start]
    A = np.column_stack((S[i//(3**a)], digits(i%(3**a),a), digits(j,d-a)))
    assert np.all((A@c)%p == 0) and np.all((A@h)%p == 0)
    return A

# 0 = established zero, 254 = exact tail, 255 = deferred, otherwise join number.
record = bytearray(4103)
hard, tails, vectors = [], [], []
tic = time.monotonic()
for t in range(15,last+1):
    j0 = bisect_left(ends,t)
    S = np.ones((1,1),np.int8)
    for j in range(j0,len(ends)):
        A = join(S,t,ends[j])
        if A is None:
            record[t] = 255
            hard.append((t,j-j0+1,len(S),ends[j]-t+1-S.shape[1]))
            break
        if not len(A):
            record[t] = j-j0+1
            break
        S = A
    else:
        d = last-t+1-S.shape[1]
        if len(S)*3**d > 100000:
            record[t] = 255
            hard.append((t,0,len(S),d))
            continue
        z0 = z02 = 0
        for s in S.tolist():
            for e in product((-1,0,1), repeat=d):
                v = s+list(e)
                if sum(x*y for x,y in zip(v,B[t:])) == 0:
                    z0 += 1
                    if sum(x*y for x,y in zip(v,H[t:])) == 0:
                        z02 += 1
                        vectors.append((t,v))
        record[t] = 254
        tails.append((t,len(S)*3**d,z0,z02))
print("join-number counts", sorted(Counter(record[15:last+1]).items()))
print("exact tails (t, checked, T0=0, both=0)", tails, "nonzero vectors", vectors)
print("deferred (t, next join, input prefixes, new free trits)", hard)
print("record_z85", base64.b85encode(zlib.compress(record,9)).decode())
print("seconds", round(time.monotonic()-tic,2), "compiler", shutil.which("g++"),
      "numba", importlib.util.find_spec("numba") is not None)
```
