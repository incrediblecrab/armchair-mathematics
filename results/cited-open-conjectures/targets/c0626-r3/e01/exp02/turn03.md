```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

# Every profile at exponent 2m is 2*c + b for one coarse profile c and
# one 16-bit vector b. A successful coarse imbalance doubles to a fine one.
X = list(product(range(2), repeat=3))
M = np.array([(1,) + x for x in X], dtype=np.int32).T
bases = []
for I in combinations(range(8), 4):
    J = tuple(i for i in range(8) if i not in I)
    T = M[:, I]
    if abs(round(np.linalg.det(T))) != 1:
        continue
    K = np.rint(np.linalg.solve(T, -M[:, J])).astype(np.int32)
    assert np.array_equal(T @ K, -M[:, J])
    bases.append((list(I), list(J), K))

sym = []
for p in permutations(range(3)):
    for f in X:
        perm = [X.index(tuple(x[p[i]] ^ f[i] for i in range(3))) for x in X]
        for s in range(2):
            sym.append([2*j + (k ^ s) for j in perm for k in range(2)])
sym = np.array(sym)
# Coordinate complements preserve the target because total imbalance is 0 mod q.
masks = np.arange(65536, dtype=np.int32)
bits = ((masks[:, None] >> np.arange(16)) & 1).astype(np.uint8)
weight = bits.sum(axis=1)
flags = list(product(range(2), repeat=4))

def omissions(q, c, lower, upper):
    h = (2*c.astype(np.int32) + 1).reshape(8, 2)
    n = 2*int(c.sum())
    candidates = (weight >= lower-n) & (weight <= upper-n)
    if not candidates.any():
        return ()
    widths = h.sum(axis=1) + 1
    I, J, K = min(bases, key=lambda a: int(np.prod(widths[a[1]])))
    # Enumerate four coefficients; solve exactly for the remaining four
    # modulo q. Each solved residue has just two possible signed lifts.
    ext = np.indices(tuple(widths[J]), dtype=np.int32).reshape(4,-1).T - h[J,1]
    r = (ext @ K.T) % q
    first = ext.sum(axis=1) + r.sum(axis=1)
    assert np.all(first % q == 0)
    par = (first // q) % 2
    req = np.zeros(len(ext), dtype=np.int32)
    for k,j in enumerate(J):
        req |= (ext[:,k] == h[j,0]).astype(np.int32) << (2*j)
        req |= (ext[:,k] == -h[j,1]).astype(np.int32) << (2*j+1)
    feasible = [(r <= h[I,0]), (q-r <= h[I,1])]
    needed = [(r == h[I,0]).astype(np.int32) << (2*np.array(I)),
              (q-r == h[I,1]).astype(np.int32) << (2*np.array(I)+1)]
    hit = np.zeros(65536, dtype=bool)
    for f in flags:
        ok = (par == (1 ^ (sum(f) % 2)))
        for k,b in enumerate(f):
            ok &= feasible[b][:,k]
        if not ok.any():
            continue
        required = req[ok].copy()
        for k,b in enumerate(f):
            required |= needed[b][ok,k].astype(np.int32)
        if (required == 0).any():
            return ()
        hit[required] = True
    # A witness requiring a given set of low bits also hits every superset.
    for i in range(16):
        t = hit.reshape(-1, 2, 1 << i)
        t[:,1,:] |= t[:,0,:]
    rows = 2*c + bits[candidates & ~hit]
    return map(bytes, rows)

# The lower endpoints are obtained by rounding down after subtracting
# at most 16 low bits. The upper endpoint tests one above the putative
# maximum; once that layer has no omissions, monotonicity excludes all higher ones.
reps = [bytes(16)]
for q,low in [(2,1), (4,18), (8,52), (16,120)]:
    high = 8*(q-1)+1
    pool = set()
    for rep in reps:
        pool.update(omissions(q, np.frombuffer(rep,dtype=np.uint8), low, high))
    reps, counts, classes = [], Counter(), Counter()
    while pool:
        rep = pool.pop()
        orbit = set(map(bytes, np.frombuffer(rep,dtype=np.uint8)[sym]))
        pool.difference_update(orbit)
        rep = min(orbit)
        reps.append(rep)
        counts[sum(rep)] += len(orbit)
        classes[sum(rep)] += 1
    print("q",q,"total : (ordered omissions, symmetry classes)",
          {t:(counts[t],classes[t]) for t in range(low,high+1)}, flush=True)
    if counts[high]:
        rep = next(r for r in reps if sum(r)==high)
        print("candidate in lexicographic vertex order, interleaved A,B:",list(rep))
        break
```
