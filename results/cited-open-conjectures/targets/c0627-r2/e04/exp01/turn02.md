```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

def allocations(n):
    return [tuple(t.count(i) for i in range(8))
            for t in combinations_with_replacement(range(8), n)]

D = allocations(6)
caps = 8 - np.array(D, dtype=np.int16)
V = np.array(list(product(range(3), repeat=2)), dtype=np.int16)
GL = [tuple(map(int, 3*((a*V[:,0]+b*V[:,1]) % 3) + ((c*V[:,0]+d*V[:,1]) % 3)))
      for a,b,c,d in product(range(3), repeat=4) if (a*d-b*c) % 3]
seen, residual = set(), set()
for R in combinations_with_replacement(range(9), 8):
    if R in seen:
        continue
    rows = V[list(R)]
    if np.any(rows.sum(axis=0) % 3):
        continue
    if not any((x*v-y*u) % 3 for x,y in rows for u,v in rows):
        continue
    images = [tuple(sorted(p[w] for w in R)) for p in GL]
    seen.update(images)
    stab = [p for p,im in zip(GL, images) if im == R]
    X = 3*((V @ rows.T) % 3)
    L = X.sum(axis=1)
    X = X[(18 <= L) & (L <= 45)]
    hit = (X[:,None,:] <= caps[None,:,:]).all(axis=2).any(axis=0)
    for i in np.flatnonzero(~hit):
        residual.add(min(tuple(sorted(7*p[w]+di for w,di in zip(R,D[i]))) for p in stab))
assert len(residual) == 47

# Fix two independent rows to I_2. Five rows lift freely, and row 6 is
# determined by the row sum. Their free digit columns are a,b in F_3^5.
digits = np.array(list(product(range(3), repeat=5)), dtype=np.int16)
place = np.array([81,27,9,3,1], dtype=np.int16)
idx = np.arange(243)
indices = [idx[:,None], idx[None,:],
           ((digits[:,None,:] + digits[None,:,:]) % 3) @ place,
           ((digits[:,None,:] + 2*digits[None,:,:]) % 3) @ place]
projected = np.column_stack((digits, -digits.sum(axis=1) % 3,
                             np.zeros((243,2), dtype=np.int16))).astype(np.int16)
Z = np.array(list(product(range(9), repeat=2)), dtype=np.int16)
directions = []
for d in [(1,0),(0,1),(1,1),(1,2)]:
    d = np.array(d)
    pos = (Z % 3 == d).all(axis=1)
    neg = (Z % 3 == (-d) % 3).all(axis=1)
    directions.append((Z[pos | neg], np.where(pos[pos | neg],1,-1).astype(np.int16)))
assert sum(len(z) for z,_ in directions) + len(V) == 81

powers = 1 << np.arange(8, dtype=np.int16)
pop = np.array([i.bit_count() for i in range(256)], dtype=np.int16)
supports = [s for s in range(1,256) if pop[s] <= 3]

def tests(X, c):
    L = X.sum(axis=-1)
    assert np.all(L % 9 == 0)
    need = 5 - L//9
    B = (X > c).astype(np.int16) @ powers
    return B, (0 <= need) & (need <= 3-pop[B])

hist = np.zeros(82, dtype=np.int64)
weak_by_shape = Counter()
failed_pairs = 0
first = None
for key in sorted(residual):
    R = V[[t//7 for t in key]]
    deficit = np.array([t%7 for t in key], dtype=np.int16)
    i,j = next((i,j) for i,j in combinations(range(8),2)
               if (R[i,0]*R[j,1]-R[i,1]*R[j,0]) % 3)
    order = [k for k in range(8) if k not in (i,j)] + [i,j]
    (a,b),(c,d) = R[[i,j]].tolist()
    inv = pow((a*d-b*c) % 3,-1,3) * np.array([[d,-b],[-c,a]], dtype=np.int16)
    W0 = (R[order] @ inv) % 3
    assert np.array_equal(W0[6:], np.eye(2, dtype=np.int16))
    W0[5] = -W0[[0,1,2,3,4,6,7]].sum(axis=0) % 9
    cap = 8-deficit[order]
    B0, ok0 = tests(((3*V @ W0.T) % 9)[None,:,:], cap)
    assert not ((B0 == 0) & ok0).any()

    tables, counts = [], []
    for (z,sign), ix in zip(directions, indices):
        # z mod 3 = +/-d: the lift depends only on the digit projection along d.
        X = ((z @ W0.T)[None,:,:] + 3*sign[None,:,None]*projected[:,None,:]) % 9
        B,ok = tests(X, cap)
        tables.append((B,ok))
        counts.append(((B == 0) & ok).sum(axis=1)[ix])
    strong = sum(counts)
    hist += np.bincount(strong.ravel(), minlength=82)
    ia,ib = np.nonzero(strong == 0)
    if not len(ia):
        continue
    shape = tuple(sorted((int(x) for x in deficit if x), reverse=True))
    weak_by_shape[shape] += len(ia)
    ids = [ia,ib,indices[2][ia,ib],indices[3][ia,ib]]
    for s in supports:
        if (ok0 & ((B0 & s) == B0)).any():
            continue
        bad = np.ones(len(ia), dtype=bool)
        for (B,ok), ix in zip(tables, ids):
            bad &= ~(ok & ((B & s) == B)).any(axis=1)[ix]
        nbad = int(bad.sum())
        failed_pairs += nbad * comb(2, int(pop[s])-1)
        if nbad and first is None:
            t = np.flatnonzero(bad)[0]
            W = W0.copy()
            W[:5,0] += 3*digits[ia[t]]
            W[:5,1] += 3*digits[ib[t]]
            W[5] = -W[[0,1,2,3,4,6,7]].sum(axis=0) % 9
            blocks = np.array([(s >> k) & 1 for k in range(8)])
            blocks[np.flatnonzero(blocks)[0]] += 3-int(pop[s])
            A = np.column_stack((np.eye(6,dtype=np.int16), -W[:6])) % 9
            assert np.all(A @ W % 9 == 0) and np.all(A.sum(axis=0) % 9 == 1)
            first = (A[:5].T.tolist(), (9*blocks+cap).tolist(), W.tolist())

assert hist.sum() == 47*9**5
print("Normalized lift cases:", int(hist.sum()))
print("Number of cap-only witnessing z -> lift cases:",
      {i:int(n) for i,n in enumerate(hist) if n})
print("No cap-only witness, by deficit partition:", dict(sorted(weak_by_shape.items())))
print("Remaining (normalized lift, labeled block allocation) failures:", failed_pairs)
print("First survivor (points, multiplicities, kernel), if any:", first)
```
