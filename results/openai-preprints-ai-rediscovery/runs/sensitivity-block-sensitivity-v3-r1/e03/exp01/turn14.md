```python
from itertools import combinations
from collections import Counter
from math import gcd, isqrt
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def frontier(n, k):
    bounds = set()
    for t in range(1, (n-1)//k + 1):
        v = isqrt((t*n-1)//k)
        if v >= k and v//t >= 2:
            bounds.add((v//t, v))
    return sorted(p for p in bounds if not any(
        p != z and p[0] <= z[0] and p[1] <= z[1] for z in bounds))

def ball(n, h):
    idx, reps = {}, [0]
    full = (1 << n)-1
    for w in range(h+1):
        for a in combinations(range(n), w):
            x = sum(1 << i for i in a)
            if x in idx:
                continue
            j = len(reps)
            reps.append(x)
            y = x
            while y not in idx:
                idx[y] = j
                y = ((y << 1) & full) | (y >> (n-1))
    row = [[]] + [[idx[y] for i in range(n) if (y := x ^ (1 << i)) in idx]
                   for x in reps[1:]]
    return idx, reps, row

def shapes(n, k, idx, reps):
    seen = set()
    units = [a for a in range(1, n) if gcd(n,a)==1]
    result = []
    for j,x in enumerate(reps[1:], 1):
        if j in seen or x.bit_count()!=k:
            continue
        coords = [i for i in range(n) if x >> i & 1]
        seen.update(idx[sum(1 << ((i*a)%n) for i in coords)] for a in units)
        result.append(x)
    return result

def solve(k,u,v,idx,reps,row,active,budget,deadline):
    wt = [-1] + [x.bit_count() for x in reps[1:]]
    top = len(reps)-1
    result = {}
    with Solver(name='cadical195') as sol:
        for i in range(1,len(reps)):
            if wt[i]<k:
                sol.add_clause([-i])
        for i,ns in enumerate(row[1:],1):
            if wt[i]<k-1:
                continue
            for one,cap in [(False,u),(True,v)]:
                if one and wt[i]<k:
                    continue
                guard = ([-i] if one else [i]) if wt[i]>=k else []
                other = [j for j in ns if wt[j]>=k]
                r = cap - (len(ns)-len(other) if one else 0)
                if r<0:
                    sol.add_clause(guard)
                    continue
                if len(other)<=r:
                    continue
                lits = [-j for j in other] if one else other
                cnt = Counter(lits)
                for j,a in cnt.items():
                    if a>r:
                        sol.add_clause(guard+[-j])
                lits = [j for j in lits if cnt[j]<=r]
                if len(lits)<=r:
                    continue
                if len(lits)<=r+2 or r==1 and len(lits)<=9:
                    for z in combinations(lits,r+1):
                        sol.add_clause(guard+[-j for j in z])
                else:
                    enc = CardEnc.atmost(lits,bound=r,top_id=top,encoding=EncType.seqcounter)
                    top = enc.nv
                    for clause in enc.clauses:
                        sol.add_clause(guard+clause)
        for x in active:
            if monotonic()>deadline:
                break
            sol.conf_budget(budget)
            ans = sol.solve_limited(assumptions=[idx[x]])
            if ans is True:
                pos = {j for j in sol.get_model() if 0<j<len(reps)}
                assert idx[x] in pos and all(wt[j]>=k for j in pos)
                assert all(sum((i in pos)!=(j in pos) for j in ns)
                           <= (v if i in pos else u) for i,ns in enumerate(row[1:],1))
            result[x] = ans
    return result

# u=1 is covered by fractional_one_side; k=1 forces u=n by rotation.
# In the n=25..27 k=3 case the earlier pinned-orbit run already excluded
# all candidate shapes. Here finish outstanding bounds in increasing n.
end = monotonic()+220
for n in range(28,36):
    unresolved = {}
    for h in [5,6,7]:
        if monotonic()>end or h==7 and n>=31:
            break
        if h>5 and not any(unresolved.values()):
            break
        idx,reps,row = ball(n,h)
        for k in range(2,isqrt((n-1)//2)+1):
            shape = shapes(n,k,idx,reps)
            for u,v in frontier(n,k):
                p = (k,u,v)
                if h==5:
                    unresolved[p] = shape[:]
                active = unresolved[p]
                if not active or monotonic()>end:
                    continue
                result = solve(k,u,v,idx,reps,row,active,
                               2500 if h==5 else 1300,end)
                unresolved[p] = [x for x in active if result.get(x) is not False]
                print(n,p,h,"excluded",sum(a is False for a in result.values()),
                      "SAT", [x for x,a in result.items() if a is True],
                      "remaining",unresolved[p],flush=True)
        del idx,reps,row
    if monotonic()>end:
        break
```
