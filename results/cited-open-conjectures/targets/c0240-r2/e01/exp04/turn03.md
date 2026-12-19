```python
from itertools import combinations, islice
from math import comb
from collections import Counter

def rotations(C, n):
    U = (1 << n) - 1
    return {((C << t) & U) | (C >> (n-t)) for t in range(n)}

def conflicts(C, translates):
    deficits = tuple({C & ~T for T in translates})
    def visit(H, removable):
        if not all(H & R for R in deficits):
            return
        yield H
        while removable:
            b = removable & -removable
            removable ^= b
            yield from visit(H ^ b, removable)
    yield from visit(C, C)

for q in (2, 3, 4, 5):
    n = q*q+q+1
    U = (1 << n)-1
    stats = Counter()
    shortest = None
    # Every perfect difference set has a unique translate containing 0 and 1.
    for rest in combinations(range(2, n), q-1):
        L = (0, 1, *rest)
        if len({(a-b) % n for a in L for b in L}) != n:
            continue
        stats["normalized lines"] += 1
        C = sum(1 << x for x in L)
        for r in range(1, n):
            C |= sum(1 << ((x+r) % n) for x in L)
            if C == U:
                break
            E = sorted({(1 << x) | (1 << ((x+d) % n))
                        for x in range(n) for d in range(r+1)
                        if ((1 << x) | (1 << ((x+d) % n))) & ~C})
            k = len(E)
            T = rotations(C,n)
            stats["instances"] += 1
            if (U ^ C).bit_count() == 1:
                b = U ^ C
                matching = {X:C & ~(X ^ b) for X in E}
                assert len(set(matching.values())) == k
                assert all(X | H == U for X,H in matching.items())
                stats["|B|=1 explicit matching"] += 1
                continue
            common = list(islice(conflicts(C,T-{C}), k))
            if len(common) == k:
                stats["common conflicts suffice"] += 1
                continue
            rows = {X:list(islice(conflicts(C,[t for t in T if not X & ~t]), k))
                    for X in E}
            owner = {}
            def augment(X, seen):
                for H in rows[X]:
                    if H not in seen:
                        seen.add(H)
                        if H not in owner or augment(owner[H], seen):
                            owner[H] = X
                            return True
                return False
            nu = sum(augment(X,set()) for X in E)
            assert all(not any(not (X|H) & ~t for t in T) for H,X in owner.items())
            if nu < k:
                J = set(E)-set(owner.values())
                while True:
                    N = {H for X in J for H in conflicts(C,[t for t in T if not X & ~t])}
                    assert N <= owner.keys()
                    new = {owner[H] for H in N}-J
                    if not new:
                        break
                    J.update(new)
                assert len(J)-len(N) == k-nu
                assert all(any(not (X|Y) & ~t for t in T) for X in J for Y in J)
                print("GAIN: q,L,r,C,J,N (sets as masks):",q,L,r,C,sorted(J),sorted(N))
                raise SystemExit
            stats["required separate matching"] += 1
            sample = (len(common)-k,L,r,k,len(common))
            shortest = min(shortest,sample) if shortest is not None else sample
    print(q, dict(stats), "worst common shortfall (delta,L,r,k,#common):",shortest)

# Seek a short uniform certificate for the remaining finite orders, using
# just deficits of sizes 1,2,3 and only the B-overlap and line-variance bounds.
for q in (7,8,9,11,13,16,17,19,23,25,27,29,31):
    n = q*q+q+1
    missed, hist = [], Counter()
    for c in range(2*q+1,n-1):  # |B|=1 already has an explicit matching
        b = n-c
        u = b*(q+1)
        h = c*q//(b+q)
        kbound = min(n*h,b*(2*h-1))
        M = [0]
        for s in (1,2,3):
            m = n-1
            if b>s:
                m = min(m,b*(b-1)//(b-s))
            if u>n*s:
                m = min(m,(n*q*b*c-u*u)//(u-n*s)**2)
            M.append(m)
        best = 0
        for j in range(4):
            f = c-M[j]
            if f<0:
                continue
            total = 0
            for d in range(min(f,3)+1):
                bad = sum(M[i]*comb(f-i,d-i) for i in range(j+1,d+1))
                total += max(0,comb(f,d)-bad)
            best = max(best,total)
        if best<kbound:
            missed.append((c,best,kbound))
        else:
            hist["certified"] += 1
    print("order",q,dict(hist),"unresolved (c,best,K)",missed,flush=True)
```
