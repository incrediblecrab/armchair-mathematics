```python
from itertools import combinations
from math import comb, gcd
import numpy as np

def mask(p):
    return sum(1 << x for x in p)

def points(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def reps(n, k, affine):
    units = [a for a in range(1, n) if gcd(n, a) == 1] if affine else [1]
    seen, ans = set(), []
    for tail in combinations(range(1, n), k - 1):
        p = (0,) + tail
        b = mask(p)
        if b not in seen:
            ans.append(b)
            for a in units:
                v = mask((a*x) % n for x in p)
                seen.update(rot(v, t, n) for t in range(n))
    assert len(seen) == comb(n, k)
    return ans

pc = np.array([x.bit_count() for x in range(65536)], dtype=np.int32)
trip = np.array([x for x in range(32) if x.bit_count() == 3])
large = np.array([x for x in range(64) if x.bit_count() >= 4])

def profiles(n, R, shifts):
    m = len(shifts)
    u = np.zeros((64, m), dtype=np.int32)
    for i in range(6):
        h = 1 << i
        np.bitwise_or(u[:h], R[shifts[:, i]], out=u[h:2*h])
    w = 1 << (n - pc[u & 65535] - pc[u >> 16])
    for i in range(6):
        v = w.reshape(-1, 2, 1 << i, m)
        v[:, 0] -= v[:, 1]
    assert w.min() >= 0 and np.all(w.sum(axis=0) == 1 << n)
    return w, w[large].sum(axis=0) + np.maximum(w[trip], w[63 ^ trip]).sum(axis=0)

original = {(16,6):(40768,516,0), (16,7):(55944,336,0),
            (18,6):(195828,2064,0), (18,7):(321780,2048,13)}
for n in range(16, 25):
    T = np.array([points(x) for x in reps(n, 6, False)], dtype=np.int32)
    ds = np.zeros((len(T), n//2), dtype=np.int32)
    rows = np.arange(len(T))
    for i, j in combinations(range(6), 2):
        delta = T[:, j] - T[:, i]
        ds[rows, np.minimum(delta, n-delta) - 1] += 1
    assert np.all(ds.sum(axis=1) == 15)

    for k in (6, 7):
        Bs = reps(n, k, True)
        target = 1 << (n-k)
        best = -1
        legal = evaluated = wins = ties = best_count = 0
        for b in Bs:
            R = np.array([rot(b,t,n) for t in range(n)], dtype=np.int32)
            d = np.array([(b & ~int(v)).bit_count() for v in R[1:1+n//2]])
            valid = ~ds[:, d == 0].any(axis=1) if np.any(d == 0) else np.ones(len(T), dtype=bool)
            legal += int(valid.sum())
            # Every accepted set contributes at least 3 witness pairs;
            # the full ground set contributes 15, so the inequality is strict.
            cut = min(best, target)
            q = np.array([target >> int(h) for h in d], dtype=np.int32)
            if 15 * int(q.max()) <= 3 * cut:
                continue
            idx = np.flatnonzero(valid & (ds @ q > 3 * cut))
            if not len(idx):
                continue
            evaluated += len(idx)
            w, M = profiles(n, R, T[idx])
            wins += int((M > target).sum())
            ties += int((M == target).sum())
            j = int(M.argmax())
            score = int(M[j])
            if score >= best:
                if score > best:
                    best, best_count = score, 0
                    cert = b, tuple(map(int,T[idx[j]])), w[:,j].copy()
                best_count += int((M == best).sum())
        if (n,k) in original:
            assert (legal,best,ties) == original[n,k]
        b,t,w = cert
        print("n,k", (n,k), "B,T reps", (len(Bs),len(T)),
              "legal",legal,"inverted",evaluated,"wins",wins,"ties",ties,
              "max/target",(best,target),"max multiplicity",best_count,
              "maximizer B,T",(points(b),t),flush=True)
        if wins:
            pick = np.where(w[trip] >= w[63 ^ trip], trip, 63 ^ trip)
            accepted = list(map(int,pick)) + list(map(int,large))
            assert all(i & j for i in accepted for j in accepted)
            direct = np.zeros(64, dtype=np.int64)
            for start in range(0, 1 << n, 65536):
                S = np.arange(start, start+65536, dtype=np.int32)
                J = np.zeros_like(S)
                for i,s in enumerate(t):
                    block = rot(b,s,n)
                    J |= ((S & block) == block).astype(np.int32) << i
                direct += np.bincount(J, minlength=64)
            assert np.array_equal(direct,w) and int(direct[accepted].sum()) == best
            print("COUNTEREXAMPLE triple masks",pick.tolist(),"weights",w.tolist(),flush=True)
            raise SystemExit
```
