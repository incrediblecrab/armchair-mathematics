```python
from math import gcd, isqrt
from collections import Counter
from itertools import combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def necklace_cube(n):
    limit = 1 << n
    index = [-1] * limit
    reps = []
    for x in range(limit):
        if index[x] >= 0:
            continue
        j = len(reps)
        reps.append(x)
        y = x
        while index[y] < 0:
            index[y] = j
            y = ((y << 1) & (limit - 1)) | (y >> (n-1))
    nbr = [[index[x ^ (1 << i)] + 1 for i in range(n)
            if index[x ^ (1 << i)] != j] for j,x in enumerate(reps)]
    return reps, nbr

def front(n,k):
    # For integral t, t*u0^2 < n/k, so every feasible t is below n/k.
    bounds = set()
    for t in range(1,(n-1)//k + 1):
        s = isqrt((t*n-1)//k)
        if s >= k and s >= t:
            bounds.add((s//t,s))
    return sorted((a,b) for a,b in bounds if not any(
        c >= a and d >= b and (c,d)!=(a,b) for c,d in bounds))

def check(n,k,reps,nbr,u,v):
    # Pins make k the smallest weight of a true mask. Any smaller true
    # mask gives an at least as good translate-packing in its own right.
    top = len(reps)
    with Solver(name='cadical195') as sol:
        sol.add_clause([i for i,x in enumerate(reps,1) if x.bit_count()==k])
        for i,x in enumerate(reps,1):
            if x.bit_count() < k:
                sol.add_clause([-i])
        for i,ls in enumerate(nbr,1):
            for guard,lits,cap in [(i,ls,u),(-i,[-j for j in ls],v)]:
                if len(lits)<=cap:
                    continue
                counts=Counter(lits)
                for j,c in counts.items():
                    if c>cap:
                        sol.add_clause([guard,-j])
                rem=[j for j in lits if counts[j]<=cap]
                if len(rem)<=cap:
                    continue
                if cap==1:
                    for p,q in combinations(rem,2):
                        sol.add_clause([guard,-p,-q])
                else:
                    enc=CardEnc.atmost(rem,bound=cap,top_id=top,
                                       encoding=EncType.seqcounter)
                    top=enc.nv
                    for clause in enc.clauses:
                        sol.add_clause([guard]+clause)
        if not sol.solve():
            return False
        positive={z for z in sol.get_model() if z>0}
        deg=[sum((i in positive)!=(j in positive) for j in ls)
             for i,ls in enumerate(nbr,1)]
        assert all(d<=(v if i in positive else u) for i,d in enumerate(deg,1))
        print("WITNESS",n,k,u,v,[x for i,x in enumerate(reps,1) if i in positive],flush=True)
        return True

for n in range(5,15):
    reps,nbr=necklace_cube(n)
    rows=[]
    for k in range(2,isqrt(n-1)+1):
        for u,v in front(n,k):
            rows.append((k,u,v,check(n,k,reps,nbr,u,v)))
    print(n,len(reps),rows,flush=True)
```
