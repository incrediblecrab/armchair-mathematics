```python
from itertools import product, combinations_with_replacement
from collections import Counter
import time
import numpy as np

start = time.monotonic()
F = list(product(range(3), repeat=2))
gl = []
for a,b,c,d in product(range(3), repeat=4):
    if (a*d-b*c) % 3:
        gl.append(tuple(3*((a*x+b*y)%3)+(c*x+d*y)%3 for x,y in F))

seen, shapes = set(), []
for Q in combinations_with_replacement(range(9), 9):
    if Q in seen:
        continue
    orbit = {tuple(sorted(g[x] for x in Q)) for g in gl}
    seen.update(orbit)
    shapes.append((Q, len(orbit)))
print("quotient orbits, multisets:", len(shapes), len(seen), flush=True)

bits = ((np.arange(1,512)[:,None] >> np.arange(9)) & 1).astype(np.int8)
sizes = bits.sum(axis=1)
digits = {}
rng = np.random.default_rng(907451)
hashweights = rng.bit_generator.random_raw(511)
status = Counter()
survivors = []
unfinished = []

def scan(Q):
    # A quotient-zero singleton needs four cancelling digits equal to 2.
    # Two such singletons together then complete to length 6, not 9.
    if Q.count(0) >= 2:
        return "two zeros", 0
    q = np.array([F[x] for x in Q], dtype=np.int8)
    mask = ((bits @ q) % 3 == 0).all(axis=1)
    U, target = bits[mask], 9-sizes[mask]
    piv = []
    for j,(x,y) in enumerate(q.tolist()):
        if (x or y) and (not piv or
            (len(piv)==1 and (int(q[piv[0],0])*y-int(q[piv[0],1])*x)%3)):
            piv.append(j)
    # Shear each quotient basis lift to have heavy coordinates (1,1,1,1).
    # All four rows are therefore interchangeable.
    free = [j for j in range(9) if Q[j] and j not in piv]
    n = len(free)
    if n not in digits:
        digits[n] = ((np.arange(3**n)[:,None] // (3**np.arange(n))) % 3).astype(np.int8)
    A = np.ones((3**n,9), dtype=np.int8)
    A[:,free] = digits[n]
    lo, hi = np.maximum(0,target-6), np.minimum(2,target)
    strict = (lo>0)|(hi<2)
    if strict.any():
        w = (-(A @ U[strict].T)) % 3
        A = A[((lo[strict]<=w)&(w<=hi[strict])).all(axis=1)]
    if not len(A):
        return "single row", 0
    W = (-(A @ U.T)) % 3
    if np.any(4*W.max(axis=0)<target) or np.any(4*W.min(axis=0)>target):
        return "row bounds", 0
    if len(A)>2600:
        unfinished.append((Q,"row count",len(A)))
        return "deferred", 0
    # Additive fingerprint for four-sum lookup only; verify exact vectors and tags.
    coeff = hashweights[mask]
    h = W.astype(np.uint64) @ coeff
    goal = np.dot(target.astype(np.uint64), coeff)
    i,j = np.triu_indices(len(A))
    hp = h[i]+h[j]
    order = np.argsort(hp)
    hs = hp[order]
    want = goal-hs[::-1]
    left = np.searchsorted(hs,want)
    hits = np.flatnonzero((left<len(hs)) & (hs[np.minimum(left,len(hs)-1)]==want))
    count = 0
    for z in hits:
        p = order[len(hs)-1-z]
        right = np.searchsorted(hs,want[z],side='right')
        for s in order[left[z]:right]:
            if j[p]>i[s]:
                continue
            rows = [i[p],j[p],i[s],j[s]]
            if np.array_equal(W[rows].sum(axis=0),target) and np.all(A[rows].sum(axis=0)%3==1):
                count += 1
                if count==1:
                    survivors.append((Q, [tuple(map(int,r)) for r in A[rows]]))
                if count==1000:
                    unfinished.append((Q,"at least 1000 solutions",len(A)))
                    return "capped", count
    return ("survived" if count else "four rows"), count

total = 0
for ix,(Q,orb) in enumerate(shapes):
    if time.monotonic()-start > 255:
        print("time stop before orbit", ix, Q, flush=True)
        break
    reason, count = scan(Q)
    status[reason]+=1
    total += count
    if count:
        print("nonempty orbit", Q, "row multisets", count, flush=True)
else:
    print("ALL QUOTIENT ORBITS PROCESSED", flush=True)
print("status:", dict(status), "solutions counted:", total)
print("deferred/capped:", len(unfinished), unfinished[:20])
print("first normalized survivors (quotient; four rows):", survivors[:5])
print("seconds:", round(time.monotonic()-start,2))
```
