```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
import numpy as np

def mons(d):
    return [tuple(s.count(i) for i in range(5))
            for s in combinations_with_replacement(range(5), d)]

allowed = sorted((u for u in mons(3) if 3 not in u[1:4]), reverse=True)
print("omega'_6, H'_6:", allowed[5], sum(x*y for x,y in zip(allowed[5], (27,9,3,1))))

def canonical(A):
    return min(tuple(sorted((x-u)*pow((v-u)%17,-1,17)%17 for x in A))
               for u in A for v in A if u != v)

weights = Counter(canonical((0,1)+s) for s in combinations(range(2,17),3))
dirs = [(1,i,j) for i,j in product(range(17), repeat=2)] + [(0,1,i) for i in range(17)] + [(0,0,1)]
M = {d:np.array(mons(d), dtype=int) for d in (3,4)}
E = {d:(np.array(dirs) @ M[d][:,2:].T)%17 for d in M}
supports = [sum(1<<j for j,x in enumerate(u) if x) for u in M[3]]
limits = [s for s in range(1,32) if s.bit_count() >= 2]

@lru_cache(None)
def rankQ(diffs):
    basis = {}
    for w in diffs:
        w = list(w)
        for j in sorted(basis):
            if w[j]:
                v = basis[j]
                w = [v[j]*x-w[j]*y for x,y in zip(w,v)]
        if any(w):
            j = next(i for i,x in enumerate(w) if x)
            g = gcd(*w)
            basis[j] = [x//g for x in w]
            if len(basis)==4:
                return 4
    return len(basis)

def obstruction(B, e, removed):
    blocks = [[u for u in b if u != removed] for b in B]
    def rk(b):
        return min(2, len({e[u] for u in b}))
    ranks = [rk(b) for b in blocks]
    if sum(map(len,blocks))-sum(ranks)<4:
        return "fewer than four cubics"
    for s in limits:
        restricted = 0
        for b,r in zip(blocks,ranks):
            outside = [u for u in b if supports[u] & ~s]
            restricted += len(b)-len(outside)-r+rk(outside)
        if restricted < s.bit_count()-1:
            return "coordinate subspace dimension obstruction"
    diffs = set()
    for b in blocks:
        groups = defaultdict(list)
        for u in b:
            groups[e[u]].append(u)
        # With one or two distinct phases, each group's indicator is in
        # the two-row span. With more, only use the all-ones indicator.
        pieces = list(groups.values()) if len(groups)<=2 else [b]
        for g in pieces:
            for u in g[1:]:
                diffs.add(tuple(M[3][u,1:]-M[3][g[0],1:]))
    if rankQ(tuple(sorted(diffs)))<4:
        return "positive-dimensional subtorus"
    return "unresolved"

hist = [Counter(),Counter()]
why = [Counter(),Counter()]
unresolved = []
for A, multiplicity in weights.items():
    B = {d:[np.flatnonzero(M[d]@A%17==t).tolist() for t in range(17)] for d in M}
    pure = {d:[next(i for i,u in enumerate(M[d]) if u[v]==d) for v in range(5)] for d in M}
    def brank(b):
        if not b:
            return np.zeros(len(dirs), dtype=int)
        return 1+np.any(E[4][:,b]!=E[4][:,b[:1]], axis=1).astype(int)
    per = [brank(b) for b in B[4]]
    pair = sum(per)
    for v in [-1,0,1,2,3,4]:
        mode = int(v>=0)
        if mode:
            t = 4*A[v]%17
            h = pair+1-per[t]+brank([i for i in B[4][t] if i!=pure[4][v]])
        else:
            h = pair
        counts = Counter(h.tolist())
        for r,n in counts.items():
            hist[mode][r] += n*16*multiplicity
        for i in np.flatnonzero(h<=29+mode):
            key = obstruction(B[3], E[3][i], pure[3][v] if mode else -1)
            why[mode][key] += 16*multiplicity
            if key=="unresolved":
                unresolved.append((A,dirs[i],v,int(h[i])))
print("weight representatives / normalized weights:", len(weights),sum(weights.values()))
for mode in (0,1):
    print("n =",34+mode,"quartic rank histogram:", sorted(hist[mode].items()),
          "threshold cases:", dict(why[mode]))
print("unresolved representative cases:",len(unresolved),"first examples:",unresolved[:12])
```
