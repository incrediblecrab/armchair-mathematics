```python
from math import comb
from bisect import bisect_right
import numpy as np
from sympy import primerange

NS = (8194, 8196, 8206, 8207, 8226, 8227, 8228, 8229, 8246)
PR = list(map(int, primerange(3, max(NS) + 1)))
ROW_CAP, SIDE_CAP = 160_000, 1_800_000

def event(n, p):
    r, h = divmod(n, p)
    assert r in (1, 2)
    j = 1 - n % 2
    W = {}
    for u in range(h + 1):
        x = 2*u - h
        a = (-1)**u * comb(h, u) * pow(x, j, p) % p
        W[u] = (a, a*x*x % p)
        if r == 2 and 2*u < h:
            W[p+u] = (-2*a % p, -2*a*x*x % p)
    return r, h, p, W

def trits(t):
    codes = np.arange(3**t, dtype=np.int64)
    A = np.empty((len(codes), t), dtype=np.int8)
    for i in range(t):
        A[:, i] = codes % 3 - 1
        codes //= 3
    return A

def sums(A, V, p):
    if not V:
        return np.zeros((len(A), 2), dtype=np.int64)
    return (A @ np.asarray(V, dtype=np.int64)) % p

def join(cols, rows, ev):
    _, _, p, W = ev
    extra = sorted(W.keys() - set(cols))
    m, N = len(extra), len(rows)
    b = min(range(m+1), key=lambda k: 3**k + N*3**(m-k))
    if max(3**b, N*3**(m-b)) > SIDE_CAP:
        return None, f"side cap: split sizes {3**b},{N*3**(m-b)}"
    left, right = extra[:m-b], extra[m-b:]
    A, B = trits(len(left)), trits(len(right))
    sa = sums(A, [W[k] for k in left], p)
    sb = sums(B, [W[k] for k in right], p)
    old = sums(rows, [W.get(k, (0,0)) for k in cols], p)
    keys = sb[:,0]*p + sb[:,1]
    perm = np.argsort(keys)
    keys = keys[perm]
    pieces, total = [], 0
    batch = max(1, 60_000 // len(A))
    for start in range(0, N, batch):
        t = (-(old[start:start+batch,None,:] + sa[None,:,:])) % p
        wanted = (t[:,:,0]*p + t[:,:,1]).ravel()
        lo = keys.searchsorted(wanted)
        count = keys.searchsorted(wanted, side="right") - lo
        total += int(count.sum())
        if total > ROW_CAP:
            return None, f"row cap: at least {total} matches"
        idx = np.flatnonzero(count)
        if len(idx):
            c = count[idx]
            rep = np.repeat(idx, c)
            offsets = np.arange(int(c.sum())) - np.repeat(c.cumsum()-c, c)
            bb = perm[lo[rep] + offsets]
            pieces.append(np.column_stack((rows[start+rep//len(A)], A[rep%len(A)], B[bb])))
    assert total > 0  # the all-zero D must survive
    return (cols + left + right, np.concatenate(pieces)), ""

def setup(n):
    q = PR[bisect_right(PR, n)-1]
    p = PR[bisect_right(PR, n//2)-1]
    h = n-2*p
    H = max(n-q, h)
    # Rank by the unsieved size of the first combined assignment space.
    trit_count = H + 1 + (h+1)//2
    return trit_count, n, p, q, H

for width, n, p, q, H in sorted(map(setup, NS)):
    events = [event(n, v) for v in reversed(PR)
              if n//3 < v <= n and n % v <= 100 and n//v in (1,2)]
    initial = sorted((e for e in events if e[0] == 1 and e[1] <= H),
                     key=lambda e:e[1])
    center = next(e for e in events if e[2] == p)
    initial.append(center)
    # Check every sparse folded coefficient against the unfurled integer
    # binomial weight at each independent index before using it as a sieve.
    L = (n+1)//2
    bn = [1]
    for k in range(1,L):
        bn.append(bn[-1]*(n-k+1)//k)
    def check(ev):
        _, _, v, W = ev
        j = 1-n%2
        for k, C in enumerate(bn):
            x = 2*k-n
            a = (1-2*(k%2))*(C%v)*pow(x,j,v)%v
            assert W.get(k,(0,0)) == (a, a*x*x%v)
    print(f"\nn={n} first_join_trits={width} q={q} p={p} h={center[1]}", flush=True)
    cols, rows = [], np.empty((1,0), dtype=np.int8)
    used = set()
    def apply(ev):
        global cols, rows
        check(ev)
        before = len(rows)*3**len(ev[3].keys()-set(cols))
        ans, reason = join(cols,rows,ev)
        if ans is None:
            print(" blocked",ev[:3],reason,flush=True)
            return False
        cols,rows = ans
        used.add(ev[2])
        zero = sorted(k for i,k in enumerate(cols) if not rows[:,i].any())
        print(" (r,h,p)",ev[:3],"assignments",before,"->",len(rows),
              "trits",len(cols),"forced_zero",zero,flush=True)
        return True
    if not all(apply(e) for e in initial):
        continue
    for _ in range(6):
        remaining = [e for e in events if e[2] not in used]
        if not remaining:
            break
        ev = min(remaining,key=lambda e:(len(e[3].keys()-set(cols)),e[1],e[0]))
        if not apply(ev):
            break
```
