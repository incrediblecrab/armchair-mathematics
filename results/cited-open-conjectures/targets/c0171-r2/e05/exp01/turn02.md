```python
from collections import Counter
from functools import lru_cache
from math import comb, isqrt

# Strengthen the existing leaf test without generating any additional graphs:
# extend the star at a maximum-degree vertex to a spanning tree, adding one
# vertex at a time. Its leaf count never falls, so n-2*rad >= Delta-2.
# Also every spanning tree contains all p original leaves.
M = 10**14
Q = M*M

@lru_cache(None)
def inv(d):
    lo = isqrt(Q // d)
    return lo, lo + (lo*lo*d != Q)

l2, u2 = inv(2)
leaf = M-l2

@lru_cache(None)
def branch(d):
    lo, hi = inv(d)
    return l2-hi, u2-lo

def profiles(n, total, low, high):
    if n == 1:
        if low <= total <= high:
            yield (total,)
        return
    for d in range(max(low, total-(n-1)*high), min(high, total//n)+1):
        for rest in profiles(n-1, total-d, d, high):
            yield (d,)+rest

def upper_S(ds, p, c):
    # Write x_d = 1/sqrt(d)-1/sqrt(2). If all chains are subdivided,
    # S = sum_v d_v*x_{d_v}^2. A direct edge adds -2*x_a*x_b.
    # At most one direct leaf per branch; the biggest possible positive
    # corrections are therefore at the min(p,b) highest-degree branches.
    ws = [branch(d)[1] for d in ds]
    U = sum(d*w*w for d,w in zip(ds,ws)) + p*leaf*leaf
    if p:
        U += 2*leaf*sum(ws[-p:])
    # All nonbridges are direct. If their spanning forest has j edges,
    # simplicity implies c <= binom(j,2), by summing over components.
    j = (1+isqrt(1+8*c))//2
    if comb(j,2) < c:
        j += 1
    assert comb(j-1,2) < c <= comb(j,2)
    U -= 2*(c+j)*branch(ds[0])[0]**2
    return U  # rigorous upper bound in units 1/Q

def graphical(ds):
    d = sorted(ds, reverse=True)
    total = 0
    for i, x in enumerate(d, 1):
        total += x
        if total > i*(i-1)+sum(min(i,y) for y in d[i:]):
            return False
    return True  # degree sum is even by construction

for k in range(18, 33):
    stages = Counter()
    survivor_b = Counter()
    examples = []
    best = None
    for b in range(5, 2*k//3+1):
        for p in range(max(0,k-comb(b,2)), k-b-3):
            c = k-p-b+1
            assert c >= 5
            for ds in profiles(b, 2*k-p, 3, b-1+p):
                if sum(max(0,d-(b-1)) for d in ds) > p:
                    continue
                stages["profiles"] += 1
                U = upper_S(ds,p,c)
                threshold = (max(p,ds[-1])-2)*Q
                margin = U-threshold
                if k == 18 and (best is None or margin > best[0]):
                    best = (margin, ds, p, c)
                if margin <= 0:
                    stages["leaf-pruned"] += 1
                    continue
                if not graphical(ds+(1,)*p):
                    stages["nongraphical"] += 1
                    continue
                stages["left"] += 1
                survivor_b[b] += 1
                if len(examples) < 3:
                    examples.append((ds,p,c))
    print("k",k,dict(stages),"remaining by b",dict(survivor_b),flush=True)
    if examples:
        print("first remaining (branch degrees,p,c):",examples,flush=True)
    if best is not None:
        print("k=18 worst certified upper bound on S-(max(p,Delta)-2):",
              f"{best[0]}/{Q}", "at (ds,p,c) =",best[1:],flush=True)
```
