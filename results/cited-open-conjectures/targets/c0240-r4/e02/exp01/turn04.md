```python
from itertools import combinations
from math import gcd, comb
from collections import Counter
import numpy as np

def mask(p):
    return sum(1 << x for x in p)

def pts(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)

def rot(x, h, n):
    return ((x << h) & ((1 << n) - 1)) | (x >> (n-h))

def shift_reps(n):
    seen, ans = set(), []
    for tail in combinations(range(1,n),5):
        t = (0,) + tail
        x = mask(t)
        if x not in seen:
            ans.append(t)
            seen.update(rot(x,(-h) % n,n) for h in t)
    assert len(seen) == comb(n-1,5)
    return np.array(ans,dtype=np.int32)

def candidate_B(n):
    # To tie or win, some non-involution difference must have defect 1 or 2.
    # Otherwise at most three pairs contribute target/2, the rest <= target/8,
    # and the full ground set makes 3*M strictly less than the pair sum.
    raw = set()
    for g in range(1,n//3+1):
        if n % g:
            continue
        L = n//g
        # A unit takes the difference to g. Translate a run start to zero.
        def run(c,s,l):
            return mask(c+g*((s+i) % L) for i in range(l))
        full = [run(c,0,L) for c in range(g)]
        def fills(skip):
            v = [0]
            for c in range(1,g):
                if c != skip:
                    v += [x | full[c] for x in v]
            return v
        f = fills(-1)
        for a in range(1,L):
            first = run(0,0,a)
            raw.update(first | x for x in f)
            for gap in range(1,L-a-1):
                for b in range(1,L-a-gap):
                    two = first | run(0,a+gap,b)
                    raw.update(two | x for x in f)
        for c in range(1,g):
            f = fills(c)
            other = [run(c,s,b) for s in range(L) for b in range(1,L)]
            for a in range(1,L):
                first = run(0,0,a)
                for second in other:
                    two = first | second
                    raw.update(two | x for x in f)
    units = [a for a in range(1,n) if gcd(n,a) == 1]
    while raw:
        b = raw.pop()
        p = pts(b)
        for a in units:
            v = mask((a*i) % n for i in p)
            raw.difference_update(rot(v,h,n) for h in range(n))
        if 4 <= len(p) < n:
            yield b

pc = np.array([x.bit_count() for x in range(65536)],dtype=np.int32)
trip = np.array([j for j in range(32) if j.bit_count() == 3])
large = np.array([j for j in range(64) if j.bit_count() >= 4])

def count(n,R,T):
    m = len(T)
    U = np.zeros((64,m),dtype=np.uint32)
    for i in range(6):
        h = 1 << i
        np.bitwise_or(U[:h],R[T[:,i]],out=U[h:2*h])
    W = np.left_shift(np.int64(1),(n-pc[U & 65535]-pc[U >> 16]).astype(np.int64))
    for i in range(6):
        v = W.reshape(-1,2,1 << i,m)
        v[:,0] -= v[:,1]
    assert W.min() >= 0 and np.all(W.sum(axis=0) == 1 << n)
    return W, W[large].sum(axis=0) + np.maximum(W[trip],W[63 ^ trip]).sum(axis=0)

for n in range(23,33):
    T = shift_reps(n)
    ds = np.zeros((len(T),n//2),dtype=np.int32)
    rows = np.arange(len(T))
    for i,j in combinations(range(6),2):
        h = T[:,j] - T[:,i]
        ds[rows,np.minimum(h,n-h)-1] += 1
    by_period = {n:(T,ds)}
    for p in range(6,n):
        if n % p == 0:
            ok = np.all(np.diff(np.sort(T % p,axis=1),axis=1) != 0,axis=1)
            by_period[p] = T[ok],ds[ok]
    # Maximum number of unordered pairs at one folded difference:
    # full cycles plus one path on the remaining vertices.
    orders = [n//gcd(n,h) for h in range(1,n//2+1)]
    caps = [3 if L == 2 else 6-int(6 % L != 0) for L in orders]
    ties, unusual, examples = Counter(), Counter(), {}
    classes = inverted = 0
    for b in candidate_B(n):
        classes += 1
        k = b.bit_count()
        target = 1 << (n-k)
        rr = [rot(b,h,n) for h in range(n)]
        period = len(set(rr))
        if period < 6:
            continue
        d = [(b & ~v).bit_count() for v in rr[1:1+n//2]]
        q = [target >> h if h else 0 for h in d]
        cut = 3*target + 12
        if sum(sorted((v for v,c in zip(q,caps) for _ in range(c)),reverse=True)[:15]) < cut:
            continue
        Ts,Ds = by_period[period]
        # d >= 1 whenever q is nonzero, so even 15*max(q) fits int32.
        assert 15*max(q) < (1 << 31)
        good = np.flatnonzero(Ds @ np.array(q,dtype=np.int32) >= cut)
        inverted += len(good)
        if not len(good):
            continue
        R = np.array(rr,dtype=np.uint32)
        for start in range(0,len(good),512):
            idx = good[start:start+512]
            W,M = count(n,R,Ts[idx])
            for j in np.flatnonzero(M >= target):
                t = tuple(map(int,Ts[idx[j]]))
                blocks = [rr[h] for h in t]
                if M[j] > target:
                    w = W[:,j]
                    pick = np.where(w[trip] >= w[63 ^ trip],trip,63 ^ trip)
                    accept = list(map(int,pick)) + list(map(int,large))
                    assert all(a & c for a in accept for c in accept)
                    # Independent count: an absent point deletes its incident labels.
                    dp = [0]*63+[1]
                    for x in range(n):
                        labels = mask(i for i,z in enumerate(blocks) if z >> x & 1)
                        nxt = dp.copy()
                        for J,z in enumerate(dp):
                            nxt[J & ~labels] += z
                        dp = nxt
                    assert dp == w.tolist() and sum(dp[J] for J in accept) == int(M[j])
                    print("WIN n,k,B,T,M,target",n,k,pts(b),t,int(M[j]),target,
                          "triples",pick.tolist(),"weights",dp,flush=True)
                    raise SystemExit
                ties[k] += 1
                core = tuple(x for x in range(n) if sum((z >> x) & 1 for z in blocks) >= 4)
                if len(core) < k-1:
                    unusual[k] += 1
                    examples.setdefault(k,(pts(b),t,core))
    print("n",n,"k=4..n-1","eligible B affine classes",classes,
          "T reps",len(T),"inverted",inverted,"wins",0,
          "ties by k",dict(sorted(ties.items())),
          "ties lacking k-1 forced points",dict(unusual),"examples",examples,flush=True)
```
