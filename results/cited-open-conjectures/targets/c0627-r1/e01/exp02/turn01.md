```python
import itertools
from collections import Counter
import numpy as np

q, r = 27, 5
m = np.array([9, 9, 26, 26, 26], dtype=np.int32)
P = (26, 26, 21)
L = r*q
assert 2*sum(m) + sum(P) == 2*L-r
ds = sorted(itertools.product(*(range(p+1) for p in P)),
            key=lambda d: (sum(d), d))

def min_D(res, C):
    # For each axis the two possible lifts have opposite parity.
    u = np.minimum(res, q-res)
    base = u.sum(axis=-1)
    flip = np.where(q-u <= m, q-2*u, 10000).min(axis=-1)
    return np.where((u > m).any(axis=-1), 10000,
                    base + ((L-C-base) % 2)*flip)

def passes(res, C):
    D = min_D(res, C)
    return (C+D <= L) & (L <= C+2*sum(m)-D)

def shifts(v):
    return np.stack([np.roll(v, j, axis=-1) for j in range(3)], axis=-2)

hist = Counter()
hard = -1
hardcase = None
misses = []
for start in range(0, q**4, q**3):
    ids = np.arange(start, start+q**3, dtype=np.int32)
    V = np.column_stack([np.ones(len(ids), dtype=np.int32)] +
                        [(ids // q**i) % q for i in (3, 2, 1, 0)])
    W = shifts(V)
    alive = np.arange(len(V))
    for d in ds[1:]:
        C = sum(d)
        res = (-d[0]*W[alive,0] - d[1]*W[alive,1] - d[2]*W[alive,2]) % q
        ok = passes(res, C)
        n = int(ok.sum())
        if n:
            hist[C] += n
            if C > hard:
                hard = C
                hardcase = (V[alive[np.flatnonzero(ok)[0]]].copy(), d)
            alive = alive[~ok]
            if not len(alive):
                break
    misses.extend(tuple(map(int, row)) for row in V[alive])

assert sum(hist.values()) + len(misses) == q**4
print("q=27 starting profile; right cyclic shifts 0,1,2")
print("minimum number of defects in a 135-term zero sum -> number of vectors:",
      sorted(hist.items()))
print("no witness:", len(misses), "first:", misses[:5])

if hardcase:
    v, d = hardcase
    W = shifts(v)
    A = np.array(ds, dtype=np.int32)
    feasible = passes((-A @ W) % q, A.sum(axis=1))
    print("first hardest v:", v.tolist(), "working triples:", int(feasible.sum()),
          "out of", len(A))
    res = (-np.array(d) @ W) % q
    caps = m.tolist()
    for delta in itertools.product(*[[z for z in range(-cap, cap+1)
                                       if z % q == residue]
                                      for cap, residue in zip(caps, res)]):
        pos = np.maximum(delta, 0)
        neg = np.maximum(-np.array(delta), 0)
        rem = L-sum(d)-int((pos+neg).sum())
        if rem < 0 or rem % 2:
            continue
        for i in range(r):
            pairs = min(rem//2, caps[i]-max(pos[i], neg[i]))
            pos[i] += pairs
            neg[i] += pairs
            rem -= 2*pairs
        if rem == 0:
            assert np.all((pos-neg + np.array(d) @ W) % q == 0)
            assert int((pos+neg).sum()) + sum(d) == L
            print("verified witness: defect counts", d, "positive axes", pos.tolist(),
                  "negative axes", neg.tolist())
            break
    else:
        raise AssertionError("interval test failed direct witness reconstruction")
```
