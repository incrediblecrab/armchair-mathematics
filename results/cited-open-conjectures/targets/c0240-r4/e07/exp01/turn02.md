```python
from collections import Counter
from itertools import combinations
from math import gcd
from time import monotonic

# Exact reduction: write C = 2^H \ (I union N). Some fixed bit pattern on
# B occurs in at least ceil(|C|/2^b) members of C. Add that slice to I.
# Any two resulting words AGREE on a translate: within the slice they
# agree on B, and all other pairs intersect on a translate. Compress each
# coordinate toward 1, moving a word only if its partner is absent.
# This preserves agreement on a translate: for different resulting bits,
# the lower word's original fiber had both bits, so original words can
# be chosen with different bits; for equal bits no agreement can be lost
# in passing from the originals to the results. The final upset is
# translate-intersecting (compare S union (H\T) with T).
# Hence alpha >= |I| + |C|/2^b. A maximum intersecting I has C empty.
# Consequently max_I [(2^b-1)|I|-|N|] = 2^b*alpha - 2^m exactly.
# Use this to optimize over ALL templates without enumerating all min-cuts.

def rot(x, t, m):
    return ((x << t) | (x >> (m - t))) & ((1 << m) - 1)

def bits(x):
    while x:
        z = x & -x
        yield z.bit_length() - 1
        x ^= z

def verify(m, B, chosen):
    import numpy as np
    U = np.arange(1 << m, dtype=np.int64)
    profile = np.zeros(len(U), dtype=np.int64)
    for t in range(m):
        A = sum(1 << ((i+t) % m) for i in bits(B))
        profile |= ((U & A) == A).astype(np.int64) << t
    hit = profile != 0
    inside = np.isin(profile, chosen)
    good = np.ones(len(U), dtype=bool)
    for s in U[inside]:
        good &= hit[U & s]
    assert np.all(good[inside])
    ni, nn = int(inside.sum()), int((~good).sum())
    k = 1 << B.bit_count()
    score = (k-1)*ni - nn
    odd = int(((U & B) == B).sum())
    size = ni*len(U) + int((good & ~inside).sum())*odd
    assert score > 0 and size == len(U)*odd + score*odd
    print("WIN m,B points,selected profile masks,I,N,score,doubled,principal:",
          m, list(bits(B)), chosen, ni, nn, score, size, len(U)*odd, flush=True)
    raise SystemExit

class Budget(Exception):
    pass

def test(m, B, deadline):
    n = 1 << m
    D = (n-1) ^ B
    target = 1 << D.bit_count()
    profiles = [0]*n
    for t in range(m):
        block = rot(D, t, m)
        x = block
        while True:
            profiles[x] |= 1 << t
            if not x:
                break
            x = (x-1) & block
    W = Counter(profiles)
    P = sorted((p for p in W if p), key=lambda p: (-W[p], p.bit_count(), p))
    w = [W[p] for p in P]
    allv = (1 << len(P))-1
    incidence = [sum(1 << j for j,p in enumerate(P) if p >> i & 1)
                 for i in range(m)]
    adj = []
    for j,p in enumerate(P):
        a = 0
        for i in bits(p):
            a |= incidence[i]
        adj.append(a ^ (1 << j))
    slices = [sum(1 << j for j,v in enumerate(w) if v >> i & 1)
              for i in range(max(w).bit_length())]
    def weight(pool):
        return sum((pool & s).bit_count() << i for i,s in enumerate(slices))
    calls = 0
    def search(pool, total, path):
        nonlocal calls
        calls += 1
        if calls & 63 == 0 and monotonic() > deadline:
            raise Budget
        if total > target:
            verify(m, B, [P[j] for j in path])
        if total + weight(pool) <= target:
            return
        order, bound = [], []
        left, ub = pool, 0
        while left:
            available = left
            first = (available & -available).bit_length()-1
            ub += w[first]  # weights decrease with index
            while available:
                z = available & -available
                j = z.bit_length()-1
                order.append(j)
                bound.append(ub)
                left ^= z
                available &= left & ~adj[j]
        for j,c in zip(reversed(order), reversed(bound)):
            if total + c <= target:
                break
            search(pool & adj[j], total+w[j], path+(j,))
            pool ^= 1 << j

    # Anchor at a profile of minimum cardinality, up to cyclic translation.
    # A one-witness anchor confines the entire family to its principal star.
    levels = {k: sum(1 << j for j,p in enumerate(P) if p.bit_count() >= k)
              for k in set(p.bit_count() for p in P)}
    roots = 0
    try:
        for j,p in enumerate(P):
            k = p.bit_count()
            if k < 2 or any(rot(p,t,m) < p for t in range(1,m)):
                continue
            roots += 1
            if monotonic() > deadline:
                raise Budget
            search(levels[k] & adj[j], w[j], (j,))
    except Budget:
        return False, roots, calls
    return True, roots, calls

end = monotonic()+255
for m in range(10,17):
    units = [a for a in range(1,m) if gcd(a,m)==1]
    full = (1 << m)-1
    for b in range(m-5,3,-1):
        seen, stats, unresolved = set(), Counter(), []
        for pts in combinations(range(m), b):
            B = sum(1 << i for i in pts)
            if B in seen:
                continue
            if monotonic() > end:
                print("partial m,b",m,b,dict(stats),"unresolved masks",unresolved,
                      flush=True)
                raise SystemExit
            orbit = {rot(sum(1 << (a*i % m) for i in pts),t,m)
                     for a in units for t in range(m)}
            seen.update(orbit)
            ok, roots, calls = test(m,B,min(end,monotonic()+1.25))
            stats["classes"] += 1
            stats["proved classes"] += int(ok)
            stats["proved labelled B"] += len(orbit)*int(ok)
            stats["anchor orbits visited"] += roots
            stats["search nodes"] += calls
            if not ok:
                unresolved.append(B)
        print("m,b",m,b,dict(stats),"unresolved masks",unresolved,flush=True)
```
