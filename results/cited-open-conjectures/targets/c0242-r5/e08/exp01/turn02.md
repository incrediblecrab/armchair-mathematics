```python
from bisect import bisect_right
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
assert ends == sorted(ends)

# mode 0: a=x, first nonzero x_t=1 by sign symmetry.
# mode 1: a=1-x up to cap, then a=0; first deviation x_t is 1 or 2.
caps = (4098, 4092)
alph = ((-1, 0, 1), (0, 1, 2))
totals = [[sum(w[:cap+1]) for w in rows] for cap in caps]

# Extra exact necessary tests, particularly useful for the constant seeds.
# For each sparse row precompute *all* attainable residues of every suffix.
def strip(p, w, mode):
    cap = caps[mode]
    idx = [k for k in range(cap+1) if w[k] % p]
    weights = np.array([w[k] % p for k in idx], dtype=np.int32)
    target = mode * sum(w[:cap+1]) % p
    can = [None]*(len(idx)+1)
    can[-1] = np.arange(p) == 0
    for j in reversed(range(len(idx))):
        can[j] = np.logical_or.reduce(
            [np.roll(can[j+1], int(z*weights[j])) for z in alph[mode]])
    return p, idx, weights, target, can

strips = [[strip(547, H, mode), strip(283, B, mode)] for mode in (0, 1)]
for p, idx, w, target, can in strips[1]:
    print("constant-prefix strip", p, "indices", idx,
          "first prefix end at which all-ones is impossible:",
          next((k for j, k in enumerate(idx, 1) if not can[j][target]), None))
sw = strips[1][0]
assert sw[1] == [1+547*j for j in range(8)]
print("547 assignments with a_1=1:",
      [a for v in product((-1,0,1), repeat=7)
       if sum(int(w)*z for w,z in zip(sw[2], a := (1,)+v)) % 547 == 0]
      if False else
      [(1,)+v for v in product((-1,0,1), repeat=7)
       if (int(sw[2][0])+sum(int(w)*z for w,z in zip(sw[2][1:],v)))%547 == 0])

def filter_strips(A, t, mode):
    for p, idx, w, target, can in strips[mode]:
        lo, hi = bisect_right(idx, t-1), bisect_right(idx, t+A.shape[1]-1)
        if lo == hi:
            if not can[hi][target]:
                return A[:0]
        else:
            cols = np.array(idx[lo:hi])-t
            s = A[:, cols] @ w[lo:hi]
            A = A[can[hi][(target-s) % p]]
    return A

def sums(weights, digits):
    u = np.zeros((1,2), dtype=np.int32)
    for w in weights:
        u = (u[:,None,:] + np.array(digits, dtype=np.int32)[None,:,None]*w).reshape(-1,2)
    return u

def decode(ids, size, mode):
    a = np.empty((len(ids), size), dtype=np.int8)
    for j in reversed(range(size)):
        a[:,j] = ids % 3 + alph[mode][0]
        ids = ids // 3
    return a

@lru_cache(None)
def prime_row(p):
    r = n-p
    # Lucas: B and H vanish past r on the lower half. On 0..r
    # both signed rows sum to zero (r>=16).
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
    L = (base[:,None,:] + sums(W[old:old+l], alph[mode])).reshape(-1,2) % p
    R = (-sums(W[old+l:hi+1], alph[mode])) % p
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
    return np.column_stack((A[li//3**l], decode(li%3**l, l, mode), decode(ri,d-l,mode)))

def run(t, mode, stats, exact_hits):
    cap = caps[mode]
    A = np.array([[1]] if mode == 0 else [[1],[2]], dtype=np.int8)
    A = filter_strips(A, t, mode)
    if not len(A):
        stats["strip before joins"] += 1
        return 8208
    for nr, i in enumerate(range(bisect_right(ends, t-1), len(ends)), 1):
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
        for suff in product(alph[mode], repeat=d):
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

# The remaining constant-seed case with no deviation through 4092.
assert totals[1][0] != 0
print("undeviating constant branch: B dot equals C(8206,4092):",
      totals[1][0] == -B[4093]*4093//8207, flush=True)
for mode, start in ((1,47), (0,17)):
    stats, hits = Counter(), []
    records = [run(t, mode, stats, hits) for t in range(start, caps[mode]+1)]
    unresolved = [t for t,z in enumerate(records,start) if z<0]
    print("mode",mode,"statistics",dict(stats),"exact hits",hits,flush=True)
    print("unresolved",len(unresolved),ranges(unresolved),flush=True)
    print("blocking primes",sorted(Counter(-z for z in records if z<0).items()),
          "signed-int16-LE record digest",sha256(np.array(records,dtype='<i2').tobytes()).hexdigest(),
          flush=True)
```
