```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import random, time
import numpy as np
from pysat.solvers import Glucose4

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def paths(A):
    def go(p, left):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        nb = A[p[-1]]
        for w in bits(left & nb):
            yield from go(p+(w,), left & ~nb)
    full = (1 << len(A))-1
    for v in range(len(A)):
        yield from go((v,), full ^ (1 << v))

def attach(A, m):
    return [s | (((m >> i) & 1) << len(A)) for i,s in enumerate(A)] + [m]

cycle = [(1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6)]
M = [m for m in range(1,64) if next(paths(attach(cycle,m)),None) is None]
pair = {}
for m,t in combinations_with_replacement(M,2):
    opts = [e for e in (0,1) if next(paths(attach(attach(cycle,m),t|(e<<6))),None) is None]
    pair[m,t] = pair[t,m] = opts

def game(A,k):
    n = len(A)
    full = (1<<n)-1
    closed = [s | (1<<v) for v,s in enumerate(A)]
    nb = [list(bits(s)) for s in closed]
    dt = np.uint32 if n <= 32 else np.uint64
    W = np.full((n,)*k, full, dtype=dt)
    for i in range(k):
        shape = [1]*k
        shape[i] = n
        W &= np.array([full^s for s in closed],dtype=dt).reshape(shape)
    sizes = []
    while True:
        sizes.append(int(np.count_nonzero(W)))
        # X[D] is the bitset of r with a safe reply to D in N[r].
        X = np.zeros_like(W)
        for r,s in enumerate(closed):
            X |= ((W & dt(s)) != 0).astype(dt) << dt(r)
        # Intersect over the Cartesian product of the cops' closed neighborhoods.
        for axis in range(k):
            T = np.moveaxis(X,axis,0)
            X = np.moveaxis(np.stack([np.bitwise_and.reduce(T[b],axis=0) for b in nb]),0,axis)
        X &= W
        if np.array_equal(W,X):
            return bool(np.all(W != 0)), sizes, W
        W = X

def exhaustive_check(A):
    for sub in combinations(range(len(A)),6):
        s = sum(1<<v for v in sub)
        if sorted((A[v]&s).bit_count() for v in sub) != [1,1,2,2,2,2]:
            continue
        seen = 1<<sub[0]
        for _ in range(5):
            for v in tuple(bits(seen)):
                seen |= A[v]&s
        if seen == s:
            return sub
    return None

rng = random.Random(610049)
def search(ms, quota, calls):
    n = 6+len(ms)
    base = cycle[:] + [0]*len(ms)
    var = {}
    edges = list(combinations(range(n),2))
    for a,b in edges:
        if b < 6:
            continue
        if a < 6:
            o = [(ms[b-6]>>a)&1]
        else:
            o = pair[ms[a-6],ms[b-6]]
        if o == [1]:
            base[a] |= 1<<b
            base[b] |= 1<<a
        elif len(o)==2:
            var[a,b] = var[b,a] = len(var)//2+1
        else:
            assert o == [0]
    with Glucose4() as sat:
        top = len(var)//2
        for C in combinations(range(n),3):
            clause = []
            for r in range(n):
                if r in C or any((base[r]>>c)&1 for c in C):
                    continue
                need = [var[r,c] for c in C if (r,c) in var]
                if not need:
                    break
                if len(need)==1:
                    clause.append(-need[0])
                else:
                    top += 1
                    clause.append(top)
                    for e in need:
                        sat.add_clause([-top,-e])
            else:
                sat.add_clause(clause)
        sat.set_phases([i if rng.randrange(2) else -i for i in range(1,len(var)//2+1)])
        wins, refinements = [], 0
        for _ in range(calls):
            if not sat.solve():
                return wins, refinements, "UNSAT after blocking survivors"
            model = {l for l in sat.get_model() if l>0}
            A = base[:]
            for a,b in edges:
                if var.get((a,b),0) in model:
                    A[a] |= 1<<b
                    A[b] |= 1<<a
            found = False
            for j,p in enumerate(paths(A)):
                found = True
                lits = []
                for a,b in combinations(p,2):
                    if (a,b) in var:
                        v = var[a,b]
                        lits.append(-v if v in model else v)
                sat.add_clause(lits)
                refinements += 1
                if j == 127:
                    break
            if found:
                continue
            closed = [s|(1<<i) for i,s in enumerate(A)]
            assert all((closed[a]|closed[b]|closed[c]) != (1<<n)-1 for a,b,c in combinations(range(n),3))
            ev3, h3, W = game(A,3)
            if ev3:
                assert exhaustive_check(A) is None
                print("CANDIDATE adjacency:", [list(bits(s)) for s in A])
                print("closed relation (unordered C in lex order, bitset of r):",
                      [int(W[c]) for c in combinations_with_replacement(range(n),3)])
                raise SystemExit
            ev2,h2,_ = game(A,2)
            wins.append((int(ev2),len(h3)-1,sum(s.bit_count() for s in A)//2))
            if len(wins)==quota:
                return wins, refinements, "quota"
            sat.add_clause([(-v if v in model else v) for (a,b),v in var.items() if a<b])
        return wins, refinements, "refinement cutoff"

small = [m for m in M if m.bit_count()==2]
start = time.monotonic()
for n in (19,21,24):
    outcomes,stats = Counter(), Counter()
    totcuts = 0
    best = None
    for trial in range(48):
        ms = cycle.copy()
        pool = (cycle, small, small+[m for m in M if m.bit_count()==3],
                M, small+small+M, cycle+cycle+M)[trial%6]
        ms += rng.choices(pool,k=n-6-len(ms))
        if trial%4 == 3:
            ms[rng.randrange(6)] = rng.choice(small)
        wins,cuts,status = search(ms,3,65)
        outcomes[status] += 1
        totcuts += cuts
        for ev2,rnds,ne in wins:
            stats[ev2,rnds] += 1
            if best is None or (ev2,rnds)>best[0]:
                best = ((ev2,rnds),ms.copy(),ne)
        if time.monotonic()-start > 225:
            break
    print("order",n,"mask batches",dict(outcomes),"lazy path clauses",totcuts,
          "survivors by (two cops lose, strict three-cop iterations)",dict(sorted(stats.items())),
          "best (key,masks,edge count)",best,flush=True)
    if time.monotonic()-start > 225:
        break
```
