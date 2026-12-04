```python
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import isqrt
import numpy as np

n, m = 8207, 4103
B = [1]
for k in range(1, m + 1):
    B.append(-B[-1] * (n + 1 - k) // k)
H = [b*k*(n-k)//(n*(n-1)) for k, b in enumerate(B)]
rows = (B, H)
primes = [p for p in range(8191, m, -1)
          if all(p % d for d in range(2, isqrt(p)+1))]
ends = [n-p for p in primes]
caps = (4098, 4092)
digits = ((-1, 0, 1), (0, 1, 2))
totals = [[sum(w[:c+1]) for w in rows] for c in caps]

# For mode 0, a=x. For mode 1, a=1-x up to cap and zero beyond.
def strip(p, w, mode):
    c = caps[mode]
    idx = np.array([k for k in range(c+1) if w[k] % p], dtype=np.int32)
    weights = np.array([w[k] % p for k in idx], dtype=np.int32)
    target = mode * sum(w[:c+1]) % p
    can = [None]*(len(idx)+1)
    can[-1] = np.arange(p) == 0
    for j in reversed(range(len(idx))):
        can[j] = np.logical_or.reduce(
            [np.roll(can[j+1], int(z*weights[j])) for z in digits[mode]])
    return p, idx, weights, target, can

strips = [[strip(547, H, mode), strip(283, B, mode)] for mode in (0, 1)]
for p, idx, w, target, can in strips[1]:
    print("strip", p, "indices", idx.tolist(), "first impossible all-one endpoint",
          next((int(k) for j, k in enumerate(idx, 1) if not can[j][target]), None))
p, idx, w, _, _ = strips[1][0]
assert idx.tolist() == [1+547*j for j in range(8)]
print("547 assignments with a_1=1:",
      [(1,)+v for v in product((-1,0,1), repeat=7)
       if (int(w[0])+sum(int(c)*z for c,z in zip(w[1:],v))) % p == 0])

def filter_strips(A, t, mode):
    for p, idx, w, target, can in strips[mode]:
        lo, hi = np.searchsorted(idx, [t, t+A.shape[1]])
        if lo == hi:
            if not can[hi][target]:
                return A[:0]
        else:
            s = A[:, idx[lo:hi]-t] @ w[lo:hi]
            A = A[can[hi][(target-s) % p]]
    return A

def sums(weights, mode):
    u = np.zeros((1,2), dtype=np.int32)
    z = np.array(digits[mode], dtype=np.int32)[None,:,None]
    for w in weights:
        u = (u[:,None,:] + z*w).reshape(-1,2)
    return u

def decode(ids, size, mode):
    a = np.empty((len(ids), size), dtype=np.int8)
    for j in reversed(range(size)):
        a[:,j] = ids % 3 + digits[mode][0]
        ids = ids // 3
    return a

@lru_cache(None)
def prime_row(p):
    r = n-p
    W = np.array([[b % p for b in w[:r+1]] for w in rows], dtype=np.int32).T.copy()
    assert not np.any(W.sum(axis=0) % p)
    return W

def join(A, t, mode, p):
    cap = caps[mode]
    W = prime_row(p)
    hi = min(n-p, cap)
    old = t+A.shape[1]
    d = hi+1-old
    assert d >= 0
    l = min(range(d+1), key=lambda h: max(len(A)*3**h, 3**(d-h)))
    if max(len(A)*3**l, 3**(d-l)) > 90000:
        return None
    base = A @ W[t:old]
    if mode and n-p > cap:
        base += W[cap+1:].sum(axis=0, dtype=np.int32)
    L = (base[:,None,:] + sums(W[old:old+l],mode)).reshape(-1,2) % p
    R = (-sums(W[old+l:hi+1],mode)) % p
    left, right = L[:,0]*p+L[:,1], R[:,0]*p+R[:,1]
    order = np.argsort(right)
    right = right[order]
    low, high = np.searchsorted(right, left), np.searchsorted(right, left, side='right')
    mult = high-low
    count = int(mult.sum())
    if count > 30000:
        return None
    li = np.repeat(np.arange(len(left)), mult)
    ri = order[np.arange(count) + np.repeat(low-(np.cumsum(mult)-mult), mult)]
    return np.column_stack((A[li//3**l], decode(li%3**l,l,mode), decode(ri,d-l,mode)))

def run(t, mode, stats, exact_hits):
    cap = caps[mode]
    A = np.array([[1]] if mode == 0 else [[1],[2]], dtype=np.int8)
    A = filter_strips(A, t, mode)
    if not len(A):
        stats["strip before joins"] += 1
        return 8208
    for nr, i in enumerate(range(bisect_left(ends,t), len(ends)), 1):
        p = primes[i]
        ext = join(A, t, mode, p)
        if ext is None:
            stats["work cap"] += 1
            return -p
        if not len(ext):
            stats["empty join "+str(nr)] += 1
            return p
        A = filter_strips(ext, t, mode)
        if not len(A):
            stats["strip after join "+str(nr)] += 1
            return 8208
        if t+A.shape[1] == cap+1:
            break
    d = cap+1-t-A.shape[1]
    assert 0 <= d <= 2
    stats["integer branches"] += 1
    stats["integer vectors"] += len(A)*3**d
    for a in A:
        for suff in product(digits[mode], repeat=d):
            x = tuple(map(int,a))+suff
            dots = [mode*totals[mode][j] + (1-2*mode)*
                    sum(z*v for z,v in zip(x,w[t:cap+1])) for j,w in enumerate(rows)]
            if dots == [0,0]:
                exact_hits.append((mode,t,x))
    return 8209

def ranges(seq):
    out = []
    for x in seq:
        if out and x == out[-1][1]+1:
            out[-1][1] = x
        else:
            out.append([x,x])
    return ','.join(str(a) if a==b else f'{a}-{b}' for a,b in out)

assert totals[1][0] == -B[4093]*4093//8207 and totals[1][0] > 0
print("undeviating positive seed: B dot = C(8206,4092) > 0", flush=True)
for mode, start in ((1,47), (0,17)):
    stats, hits = Counter(), []
    records = [run(t, mode, stats, hits) for t in range(start, caps[mode]+1)]
    unresolved = [t for t,z in enumerate(records,start) if z<0]
    print("mode",mode,"statistics",dict(stats),"exact hits",hits,flush=True)
    print("unresolved",len(unresolved),ranges(unresolved),flush=True)
    print("signed-int16-LE record digest",
          sha256(np.array(records,dtype='<i2').tobytes()).hexdigest(),flush=True)
```
