```python
from math import comb
from functools import lru_cache
from collections import Counter
from heapq import heappush, heappop
from time import monotonic

def cat(j):
    return comb(2*j, j)//(j+1)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def experiment(n, seconds):
    stop = monotonic() + seconds
    full = (1 << n)-1
    def rot(a, k):
        return ((a << k) | (a >> (n-k))) & full
    def reflect(a):
        return sum(1 << ((-i) % n) for i in bits(a))

    sep = [a for a in range(1 << n) if not a & rot(a, 1)]
    w = {a: sum((-1)**((b^a).bit_count()) * cat(n-b.bit_count()-2)
                for b in sep if a & b == a) for a in sep}

    # Independent weight check: split at the triangle incident to side (0,n-1).
    def ear(i, j):
        if j-i == 2:
            return 1 << (i+1)
        if j-i == n-2:
            return 1 << ((j+1) % n)
        return 0
    @lru_cache(None)
    def triang(i, j):
        if j-i == 1:
            return [0]
        return [a | b | ear(i,k) | ear(k,j)
                for k in range(i+1, j)
                for a in triang(i,k) for b in triang(k,j)]
    hist = Counter(triang(0,n-1))
    assert hist == Counter({a:t for a,t in w.items() if t})
    assert sum(hist.values()) == cat(n-2)
    assert sum(t for a,t in hist.items() if a & 1) == cat(n-3)

    active = {a for a in sep if a.bit_count() >= 3 and w[a] > 0}
    # Contiguous rotation orbits, in decreasing weight within each layer.
    orbits = sorted({tuple(sorted({rot(a,k) for k in range(n)})) for a in active},
                    key=lambda o: (o[0].bit_count(), -w[o[0]], o))
    A = [a for o in orbits for a in o]
    m = len(A)
    allv = (1 << m)-1
    def pack(pred):
        return sum(1 << j for j,a in enumerate(A) if pred(a))
    incompatible = [pack(lambda b: not a & b) for a in A]
    down = [pack(lambda b: a & b == b) for a in A]
    pairs = [(1 << i) | (1 << ((i+2) % n)) for i in range(n)]
    maximal = {a for a in active if not any(a != b and a & b == a for b in active)}
    witnesses = [pack(lambda a: a in maximal and p & a == p) for p in pairs]

    # Each selected mask may be extended to every separated superset.
    # For every required pair, delete candidates meeting none of its remaining
    # maximal witnesses. This also forces a witness when only one remains.
    supports = []
    for group in witnesses:
        d = {0: 0}
        for j in bits(group):
            d.update({s | (1 << j): u | (allv ^ incompatible[j])
                      for s,u in list(d.items())})
        supports.append(d)
    def propagate(P):
        while P:
            old = P
            for g,d in zip(witnesses, supports):
                P &= d[P & g]
                if not P:
                    return 0
            if P == old:
                break
        return P

    # Exact upper bound: precompute the clique number on EVERY subset of
    # each rotation orbit; then apply Talbot's count cap across each layer.
    layers = {}
    offset = 0
    for o in orbits:
        mask = (1 << len(o))-1
        dp = bytearray(mask+1)
        for s in range(1,mask+1):
            b = s & -s
            j = offset + b.bit_length()-1
            r = s ^ b
            dp[s] = max(dp[r], 1+dp[r & ~(incompatible[j] >> offset)])
        k = o[0].bit_count()
        layers.setdefault(k, []).append((offset,mask,dp,w[o[0]]))
        offset += len(o)
    layerdata = [(comb(n-k-1,k-1), entries) for k,entries in layers.items()]
    def upper(P):
        u = 0
        for cap,entries in layerdata:
            for off,mask,dp,wt in entries:
                take = min(cap,dp[(P >> off) & mask])
                u += take*wt
                cap -= take
                if not cap:
                    break
        return u

    # Split by the first represented dihedral orbit. Rotate/reflect one
    # selected member to its representative, without assuming family symmetry.
    dorbits = sorted({tuple(sorted({rot(b,k) for b in (a,reflect(a))
                                   for k in range(n)})) for a in A},
                     key=lambda o: (o[0].bit_count(), -w[o[0]], o))
    queue = []
    remaining = allv
    for o in dorbits:
        j = A.index(o[0])
        P = propagate(remaining & ~incompatible[j])
        if P:
            heappush(queue,(-upper(P),P))
        remaining &= ~sum(1 << A.index(a) for a in o)

    best, sol, nodes = -1, [], 0
    def save(P):
        nonlocal best, sol
        F = sorted(A[j] for j in bits(P))
        assert all(a & b for a in F for b in F)
        assert all(any(a & p == p for a in F) for p in pairs)
        val = sum(hist[a] for a in F)
        if val > best:
            best, sol = val, F
    def children(P):
        # Exclude v and all subsets, or include v and exclude its conflicts.
        # In the latter branch v and its supersets become isolated from conflicts.
        nonlocal nodes
        nodes += 1
        pick, score = -1, -1
        for j in bits(P):
            neighbors = (P & incompatible[j]).bit_count()
            if neighbors:
                loss = (P & down[j]).bit_count()
                s = min(loss,neighbors)*32 + min(31,max(loss,neighbors))
                if s > score:
                    pick,score = j,s
        if pick < 0:
            save(P)
            return []
        out = []
        for kill in (down[pick], incompatible[pick]):
            Q = propagate(P & ~kill)
            if Q:
                u = upper(Q)
                if u > best:
                    out.append((-u,Q))
        return out

    print("START", n, "eligible masks", m, "star", cat(n-3),
          "orbit/layer bound", upper(allv),
          "max root bound", -queue[0][0] if queue else None, flush=True)
    # First get feasible incumbents by diving down the most promising roots.
    for entry in sorted(queue)[:8]:
        stack = [entry]
        for _ in range(150):
            if not stack:
                break
            neg,P = stack.pop()
            if -neg > best:
                kids = children(P)
                stack.extend(sorted(kids,reverse=True))
                if not kids and best >= 0:
                    break
    while queue and -queue[0][0] > best and monotonic() < stop:
        _,P = heappop(queue)
        for entry in children(P):
            heappush(queue,entry)
    ub = max(best,-queue[0][0] if queue else -1)
    minimal = [a for a in sol if not any(b != a and a & b == b for b in sol)]
    if sol:
        assert set(sol) == {a for a in active if any(a & b == b for b in minimal)}
    print("RESULT", n, "LB", best, "certified UB", ub, "star", cat(n-3),
          "nodes", nodes, "queue", len(queue), "selected masks", len(sol),
          "minimal generators (decimal bit masks)", minimal, flush=True)

for n,seconds in [(10,20),(11,50),(12,205)]:
    experiment(n,seconds)
```
