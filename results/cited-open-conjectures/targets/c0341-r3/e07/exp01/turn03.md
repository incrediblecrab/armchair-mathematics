```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from time import monotonic

# Complete missing pairs in a tree decomposition by paired paths: choose an
# even length L in [2,8] with 9-d_odd <= L <= d_even. Such an L exists since
# d_even+d_odd >= 9. Thus it suffices to handle complete labelings of each bag.
# Test for a universal gluing rule on four-terminal overlaps of five-vertex bags.
T = monotonic()
def E(n):
    return tuple(combinations(range(n),2))
def eligible(n,p):
    d = dict(zip(E(n),p))
    for a,b,c in combinations(range(n),3):
        q = (d[a,b], d[a,c], d[b,c])
        if sum(q)>9 or 2*max(q)>sum(q):
            return False
    return True
def perm_edges(n,v):
    return tuple(E(n).index(tuple(sorted((v[a],v[b])))) for a,b in E(len(v)))
perms = {n:list(permutations(range(n))) for n in (4,5)}
pe = {n:[perm_edges(n,v) for v in perms[n]] for n in perms}
def move(p,ii):
    return tuple(p[i] for i in ii)
@lru_cache(None)
def canon(n,p):
    return min((move(p,ii),j) for j,ii in enumerate(pe[n]))
P4 = sorted({canon(4,p)[0] for p in product(range(1,5),repeat=6) if eligible(4,p)})
id4 = {p:i for i,p in enumerate(P4)}
P5 = set()
for p in P4:
    for s in product(range(1,5),repeat=4):
        old = dict(zip(E(4),p))
        q = tuple(s[a] if b==4 else old[a,b] for a,b in E(5))
        if eligible(5,q):
            P5.add(canon(5,q)[0])
P5 = sorted(P5)

# Color orbits are exact multisets of the seven color-incidence columns.
triples = [x for x in range(128) if x.bit_count()==3]
def key(row):
    return tuple(sorted(sum(((x>>c)&1)<<i for i,x in enumerate(row)) for c in range(7)))
def next_reps(old):
    new = {}
    for row in old:
        for x in triples:
            q = row+(x,)
            new.setdefault(key(q),q)
    return list(new.values())
R = [()]
for i in range(4):
    R = next_reps(R)
R4,R5 = R,next_reps(R)
oi4 = {key(r):i for i,r in enumerate(R4)}
def dist(r):
    return [3-(r[a]&r[b]).bit_count() for a,b in E(len(r))]
D4 = np.array([dist(r) for r in R4],dtype=np.int8)
D5 = np.array([dist(r) for r in R5],dtype=np.int8)
relab4 = np.array([[oi4[key(move(r,v))] for r in R4] for v in perms[4]])
aut = [[j for j,ii in enumerate(pe[4]) if move(p,ii)==p] for p in P4]
F = list(combinations(range(5),4))
fe = [perm_edges(5,v) for v in F]
fo = np.array([[oi4[key(move(r,v))] for r in R5] for v in F])
def compatible(D,p):
    p = np.array(p,dtype=np.int8)
    return ((D<=p)&(D>=p-1)).all(axis=1)
initial = np.array([compatible(D4,p) for p in P4])
constraints = []
for p in P5:
    idx = np.flatnonzero(compatible(D5,p))
    bags,cols = [],[]
    for j,ii in enumerate(fe):
        q,perm = canon(4,move(p,ii))
        bags.append(id4[q])
        cols.append(relab4[perm,fo[j,idx]])
    constraints.append((bags,np.stack(cols,axis=1)))
print("K4/K5 eligible label classes and ordered color orbits:",
      len(P4),len(P5),len(R4),len(R5),flush=True)
print("K5 eligible classes with no (7:3) witness:",
      sum(len(c)==0 for b,c in constraints),flush=True)

# live[p,i] means that this particular ordered boundary orbit is accepted.
# For EVERY labeled one-vertex extension, EVERY live orbit must extend,
# with all other faces live. Close deletions under boundary automorphisms.
live = initial.copy()
for depth in range(12):
    updated = live.copy()
    for bags,cols in constraints:
        ok = np.ones(len(cols),dtype=bool)
        for j,b in enumerate(bags):
            ok &= live[b,cols[:,j]]
        for j,b in enumerate(bags):
            hit = np.zeros(len(R4),dtype=bool)
            hit[cols[ok,j]] = True
            updated[b] &= hit
    for b,a in enumerate(aut):
        updated[b] = updated[b,relab4[a]].all(axis=0)
    sizes = updated.sum(axis=1)
    print("depth",depth+1,"remaining ordered states",int(sizes.sum()),
          "size histogram",dict(sorted(Counter(map(int,sizes)).items())),
          "first empty label",next((p for p,v in zip(P4,sizes) if not v),None),
          "elapsed",round(monotonic()-T,2),flush=True)
    if np.array_equal(updated,live) or not updated.any():
        break
    live = updated
```
