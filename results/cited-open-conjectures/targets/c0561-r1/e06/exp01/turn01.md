```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

N, S = 512, 31
bits = range(N)
wt = [a.bit_count() for a in bits]
weights = (252,224,189,144,84)
dom = np.array([[(a != b and (a & b) == a) for b in bits] for a in bits], dtype=bool)
pos = csr_matrix(dom)
inc = ~(dom | dom.T)
trace = {q: {r: sum(1 << a for a in bits if a & q == r)
             for r in bits if r & q == r} for q in bits if wt[q] <= 5}
def mask(F): return sum(1 << int(a) for a in F)
def sh(F,q): return all(F & bucket for bucket in trace[q].values())
def width(U):
    P = pos[U][:,U]
    m = maximum_bipartite_matching(P, perm_type='column')
    left = set(np.flatnonzero(m < 0))
    right = set()
    todo = list(left)
    inv = {j:i for i,j in enumerate(m) if j>=0}
    while todo:
        i = todo.pop()
        for j in P.indices[P.indptr[i]:P.indptr[i+1]]:
            if j == m[i] or j in right: continue
            right.add(j)
            if j in inv and inv[j] not in left:
                left.add(inv[j]); todo.append(inv[j])
    F = [int(U[i]) for i in left-right]
    assert len(F) == len(U) - len(inv)
    return F
def stats(F):
    f = mask(F)
    h = [sum(sh(f,q) for q in trace if wt[q]==j) for j in range(6)]
    return h, 252*len(F)-sum(x*y for x,y in zip(weights,h))

near = None
for i in range(4):
    qin = (1<<i)-1
    qout = ((1<<(4-i))-1)<<5
    Q = qin|qout
    for u,v in product(range(i+1),range(5-i)):
        R = ((1<<u)-1) | (((1<<v)-1)<<5)
        ok = np.array([a&Q != R for a in bits])
        cells = [R&qout,qout&~R,480&~qout]
        seen = set(); ub = lb = tested = eligible = 0
        closest = None
        for x,y in product(range(0,N,32),repeat=2):
            b = S|y
            if (x&b)==x or not(ok[x] and ok[b]): continue
            key = tuple(((x&~y&c).bit_count(),(y&~x&c).bit_count(),(x&y&c).bit_count()) for c in cells)
            if key in seen: continue
            seen.add(key)
            U = np.flatnonzero(ok & inc[x] & inc[b])
            if not sh(mask(U),S): continue
            eligible += 1
            F = width(U)
            assert x in F and b in F
            ub = max(ub,len(F))
            if not sh(mask(F),S): continue
            tested += 1
            lb = max(lb,len(F))
            h,D = stats(F)
            assert not sh(mask(F),Q)
            if closest is None or D>closest: closest=D
            if near is None or D>near[0]: near=(D,len(F),h,(i,u,v),sorted(F))
        print((i,u,v),'endpoint_orbits',eligible,'width_bounds',(lb,ub),
              'shattered_width_witnesses',tested,'max_observed_deficit',closest,flush=True)
print('closest direct certificate:',near)
```
