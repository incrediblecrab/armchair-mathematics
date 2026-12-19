```python
from itertools import combinations
from math import isqrt
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Tighten the uniform step bound from the same u<=10000 search.
# The additional mask obstruction is Fermat's theorem: four distinct
# integer squares cannot be in arithmetic progression.
def transition(s, d, T):
    # First integer H for which sqrt(H)*(sqrt(s+d)-sqrt(s)) >= T.
    def small(H):
        z = d*H - T*T
        return z < 0 or z*z < 4*T*T*s*H
    lo, hi = 0, 10**12
    assert not small(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if small(mid):
            lo = mid
        else:
            hi = mid
    return hi

def need(mask, cuts):
    H = 0
    for d, row in cuts.items():
        starts = mask & (mask >> d)
        if starts:
            starts ^= 1 << (starts.bit_length()-1)
        if starts:
            # At most one forced-small start: the second latest must escape.
            H = max(H, row[starts.bit_length()-1])
    return H

def has_four(mask, N):
    return any(mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d))
               for d in range(1, (N-1)//3+1))

for N in (70, 77):
    target = 1+sum(isqrt(1+24*i)**2 == 1+24*i for i in range(N))
    even = {d: [transition(i,d,20002) for i in range(N-d)] for d in range(1,7)}
    odd = {d: [transition(i,d,10001) for i in range(N-d)] for d in range(1,7)}

    # For an odd step, the square residues modulo 256 leave few enough
    # available positions to enumerate the target-sized masks directly.
    qr = {i*i % 256 for i in range(256)}
    covers = set()
    for q in range(1,256,2):
        for a in qr:  # index 0 has been shifted to the first hit
            mask = sum(1 << i for i in range(N) if (a+i*q) % 256 in qr)
            if mask.bit_count() >= target:
                covers.add(mask)
    survivors = set()
    for mask in covers:
        sites = [1 << i for i in range(1,N) if (mask >> i) & 1]
        for drop in combinations(sites, mask.bit_count()-target):
            sub = mask ^ sum(drop)
            if not has_four(sub,N):
                survivors.add(sub)
    odd_min = None
    if survivors:
        h, m = min((need(m,odd),m) for m in survivors)
        odd_min = h + (h % 2 == 0)
    print("N",N,"odd step: mod-256 covers of sufficient size",len(covers),
          "distinct target masks after no-four-AP",len(survivors),
          "first odd H passing relaxation (None = no odd step at any height)",
          odd_min, flush=True)

    # Even q: every root increment is even. A repeated forced-small gap
    # has normalized larger increment <=10000, also after replacing an
    # interleaved pair of gap-d pairs by the two shorter gap-k pairs.
    pool = IDPool()
    x = [pool.id(('hit',i)) for i in range(N)]
    clauses = [[x[0]]]
    clauses.extend(CardEnc.atleast(lits=x,bound=target,vpool=pool,
                                   encoding=EncType.totalizer).clauses)
    for d in range(1,(N-1)//3+1):
        for i in range(N-3*d):
            clauses.append([-x[i+j*d] for j in range(4)])
    active = {}
    for d in range(1,7):
        n = N-d
        seen = [pool.id(('seen',d,i)) for i in range(n)]
        flags = [pool.id(('active',d,i)) for i in range(n)]
        active[d] = flags
        for i in range(n):
            clauses.append([-x[i],-x[i+d],seen[i]])
            if i+1 < n:
                clauses.extend(([-seen[i+1],seen[i]],
                                [-flags[i],flags[i+1]],
                                [-flags[i],-x[i],-x[i+d],-seen[i+1]]))
    events = sorted({0} | {h+(h%2) for row in even.values() for h in row})
    with Solver(name='g4', bootstrap_with=clauses) as solver:
        def feasible(H):
            assumptions = []
            for d, row in even.items():
                i = next((i for i,h in enumerate(row) if h > H),None)
                if i is not None:
                    assumptions.append(active[d][i])
            return solver.solve(assumptions=assumptions)
        lo, hi = 0, len(events)-1
        assert not feasible(events[lo]) and feasible(events[hi])
        while hi-lo > 1:
            mid = (lo+hi)//2
            if feasible(events[mid]):
                hi = mid
            else:
                lo = mid
        even_min = events[hi]
        assert not feasible(even_min-2) and feasible(even_min)
        model = set(solver.get_model())
        S = [i for i,v in enumerate(x) if v in model][:target]
        m = sum(1 << i for i in S)
        h = need(m,even)
        assert S[0] == 0 and len(S) == target and not has_four(m,N)
        assert h+(h%2) == even_min
    print("N",N,"first even H passing relaxation",even_min,
          "relaxation witness only",S,
          "all steps with 0 < |q| <=",min(even_min,odd_min or even_min)-1,
          "excluded",flush=True)
```
