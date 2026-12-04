```python
from itertools import combinations
from math import gcd, comb
from collections import Counter
import numpy as np

def points(x):
    return tuple(i for i in range(x.bit_length()) if (x >> i) & 1)

def rot(x, s, n):
    return ((x << s) & ((1 << n) - 1)) | (x >> (n - s))

def shifts(n):
    seen, ans = set(), []
    for tail in combinations(range(1, n), 5):
        t = (0,) + tail
        x = sum(1 << i for i in t)
        if x not in seen:
            ans.append(t)
            seen.update(rot(x, i, n) for i in range(n))
    assert len(seen) == comb(n, 6)
    return np.array(ans, dtype=np.int32)

def affine_reps(n):
    units = [a for a in range(1, n) if gcd(n, a) == 1]
    seen = bytearray(1 << n)
    limit = (1 << n) - 1
    covered = 0
    for b in range(1 << n):
        if seen[b] or not (4 <= b.bit_count() < n):
            continue
        p = points(b)
        for a in units:
            v = sum(1 << ((i*a) % n) for i in p)
            if seen[v]:
                continue
            while not seen[v]:
                seen[v] = 1
                covered += 1
                v = ((v << 1) & limit) | (v >> (n-1))
        yield b
    assert covered == sum(comb(n,k) for k in range(4,n))

pc = np.array([x.bit_count() for x in range(65536)], dtype=np.int32)
trip = np.array([x for x in range(32) if x.bit_count() == 3])
large = np.array([x for x in range(64) if x.bit_count() >= 4])

def count_profiles(n, R, T):
    m = len(T)
    U = np.zeros((64,m), dtype=np.int32)
    for i in range(6):
        h = 1 << i
        np.bitwise_or(U[:h], R[T[:,i]], out=U[h:2*h])
    W = 1 << (n - pc[U >> 16] - pc[U & 65535])
    for i in range(6):
        v = W.reshape(-1,2,1 << i,m)
        v[:,0] -= v[:,1]
    assert W.min() >= 0 and np.all(W.sum(axis=0) == 1 << n)
    return W, W[large].sum(axis=0) + np.maximum(W[trip], W[63 ^ trip]).sum(axis=0)

old = {(16,6):0,(16,7):0,(17,6):0,(17,7):0,(18,6):0,(18,7):13,
       (19,6):0,(19,7):0,(20,6):6,(20,7):0,(21,6):0,(21,7):0,
       (22,6):0,(22,7):0}

for n in range(6,23):
    T = shifts(n)
    ds = np.zeros((len(T),n//2), dtype=np.int32)
    rows = np.arange(len(T))
    for i,j in combinations(range(6),2):
        h = T[:,j] - T[:,i]
        ds[rows,np.minimum(h,n-h)-1] += 1
    by_period = {}
    for p in range(6,n+1):
        if n % p == 0:
            ok = np.all(np.diff(np.sort(T % p,axis=1),axis=1) != 0,axis=1)
            by_period[p] = T[ok], ds[ok]
    ties, tie_B = Counter(), Counter()
    legal = inverted = classes = 0
    first = {}
    for b in affine_reps(n):
        classes += 1
        k = b.bit_count()
        target = 1 << (n-k)
        R = np.array([rot(b,h,n) for h in range(n)], dtype=np.int32)
        p = len(set(R.tolist()))
        if p < 6:
            continue
        Ts, Ds = by_period[p]
        legal += len(Ts)
        d = [(b & ~int(r)).bit_count() for r in R[1:1+n//2]]
        q = np.array([(target >> h) if h else 0 for h in d], dtype=np.int32)
        # 3*M <= total witness-pair incidences - 12: the full set alone
        # contributes all 15 pairs rather than the minimum of 3.
        cut = 3*target + 12
        if 15*int(q.max()) < cut:
            continue
        good = np.flatnonzero(Ds @ q >= cut)
        inverted += len(good)
        if not len(good):
            continue
        W, M = count_profiles(n,R,Ts[good])
        if np.any(M > target):
            j = int(M.argmax())
            t = tuple(map(int,Ts[good[j]]))
            w = W[:,j]
            pick = np.where(w[trip] >= w[63 ^ trip],trip,63 ^ trip)
            accepted = list(map(int,pick)) + list(map(int,large))
            assert all(i & j for i in accepted for j in accepted)
            direct = np.zeros(64,dtype=np.int64)
            for s in range(0,1 << n,65536):
                S = np.arange(s,min(s+65536,1 << n),dtype=np.int32)
                J = np.zeros_like(S)
                for i,h in enumerate(t):
                    J |= ((S & R[h]) == R[h]).astype(np.int32) << i
                direct += np.bincount(J,minlength=64)
            assert np.array_equal(direct,w) and int(direct[accepted].sum()) == int(M[j])
            print("WIN n,k,B,T,M,target",n,k,points(b),t,int(M[j]),target,
                  "triple masks",pick.tolist(),"weights",w.tolist(),flush=True)
            raise SystemExit
        js = np.flatnonzero(M == target)
        if len(js):
            ties[k] += len(js)
            tie_B[k] += 1
            first.setdefault(k,(points(b),tuple(map(int,Ts[good[js[0]]]))))
    for (nn,k),v in old.items():
        if nn == n:
            assert ties[k] == v
    print("n",n,"k range",(4,n-1),"B classes",classes,"legal",legal,
          "inverted",inverted,"wins",0,"ties[k]=(representative pairs,B classes)",
          {k:(ties[k],tie_B[k]) for k in sorted(ties)},flush=True)
    print("first tie (B,T) by k",first,flush=True)
```
