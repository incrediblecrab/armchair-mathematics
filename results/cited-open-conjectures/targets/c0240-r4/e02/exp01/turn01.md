```python
from itertools import combinations
from math import gcd, comb
from collections import Counter
import numpy as np

def mask(points):
    return sum(1 << x for x in points)

def points(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def representatives(n, k, affine):
    units = [a for a in range(1, n) if gcd(a, n) == 1] if affine else [1]
    seen, reps = set(), []
    for p in combinations(range(n), k):
        b = mask(p)
        if b in seen:
            continue
        reps.append(b)
        for a in units:
            v = mask((a*x) % n for x in p)
            seen.update(rot(v, t, n) for t in range(n))
    assert len(seen) == comb(n, k)
    return reps

left = np.array([j for j in range(32) if j.bit_count() == 3])
right = 63 ^ left
large = np.array([j for j in range(64) if j.bit_count() >= 4])

for n in (16, 18):
    T = np.array([points(t) for t in representatives(n, 6, False)], dtype=np.int32)
    sup = np.array([1 << (n-x.bit_count()) for x in range(1 << n)], dtype=np.int32)
    for k in (6, 7):
        Bs = representatives(n, k, True)
        target = 1 << (n-k)
        hist = Counter()
        top_by_B = Counter()
        best = -1
        winners = ties = legal = 0
        for b in Bs:
            R = np.array([rot(b,t,n) for t in range(n)], dtype=np.int32)
            period = len(set(R.tolist()))
            valid = np.all(np.diff(np.sort(T % period, axis=1), axis=1) != 0, axis=1)
            shifts = T[valid]
            m = len(shifts)
            if not m:
                continue
            legal += m
            U = np.empty((64,m), dtype=np.int32)
            U[0] = 0
            for i in range(6):
                h = 1 << i
                np.bitwise_or(U[:h], R[shifts[:,i]], out=U[h:2*h])
            W = sup[U]
            for i in range(6):
                h = 1 << i
                v = W.reshape(-1,2,h,m)
                v[:,0] -= v[:,1]
            assert W.min() >= 0 and np.all(W.sum(axis=0) == 1 << n)
            M = W[large].sum(axis=0) + np.maximum(W[left], W[right]).sum(axis=0)
            winners += int(np.count_nonzero(M > target))
            ties += int(np.count_nonzero(M == target))
            vals, counts = np.unique(M, return_counts=True)
            hist.update(dict(zip(map(int,vals),map(int,counts))))
            col = int(M.argmax())
            val = int(M[col])
            top_by_B[val] += 1
            if val > best:
                best = val
                saved = b, tuple(map(int,shifts[col])), W[:,col].copy()
        b, t, w = saved
        pick = np.where(w[left] >= w[right], left, right)
        accepted = list(map(int,pick)) + list(map(int,large))
        assert all(i & j for i in accepted for j in accepted)
        # Recount this extremizer directly from containment, independent of inversion.
        S = np.arange(1 << n, dtype=np.int32)
        profiles = np.zeros_like(S)
        for i,s in enumerate(t):
            r = rot(b,s,n)
            profiles |= ((S & r) == r).astype(np.int32) << i
        direct = np.bincount(profiles, minlength=64)
        assert np.array_equal(direct,w) and int(direct[accepted].sum()) == best
        print("n,k", (n,k), "B affine reps",len(Bs),"T translation reps",len(T),
              "legal rep pairs",legal,"strict wins",winners,"ties",ties,
              "best/target", (best,target),"B reps reaching best",top_by_B[best],
              "largest (M,multiplicity)",sorted(hist.items(),reverse=True)[:5],flush=True)
        print("B",points(b),"T",t,"chosen triple masks",pick.tolist(),
              "weight at masks 0..63",w.tolist(),flush=True)
```
