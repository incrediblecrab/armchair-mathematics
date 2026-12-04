```python
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations
from math import lcm
import random
import numpy as np

# Boundary normalization: the nonroot gaps equal 1 before clearing denominators.
# These are tests of the boundary conditions, not assumed strict parent graphs.
def examine(F, v, d):
    n = len(F)
    U = set(range(n))
    if v in F[d]:
        return
    def reach(i,H):
        return (F[i] | set().union(*(F[k] for k in F[i] & H))) & H
    R = [reach(i,U) for i in U]
    M = [[2*int(j in F[i])-int(j in R[i]) for j in range(n)] for i in range(n)]
    rows = sorted(U-{v})
    cols = sorted(U-{d})
    A = np.array([[M[i][j] for j in cols] for i in rows], dtype=float)
    try:
        sol = np.linalg.solve(A,np.ones(n-1))
    except np.linalg.LinAlgError:
        return
    if not np.all(np.isfinite(sol)) or min(sol) < 1e-7 or max(sol) > 1e5:
        return
    fr = [Q(float(a)).limit_denominator(10000) for a in sol]
    k = reduce(lcm,(a.denominator for a in fr),1)
    z = [0]*n
    for j,a in zip(cols,fr):
        z[j] = int(k*a)
    gap = [sum(a*b for a,b in zip(row,z)) for row in M]
    if any(gap[i]!=k for i in rows) or gap[v]>0:
        return
    H = U-{v,d}
    wt = lambda S: sum(z[i] for i in S)
    T = {i:reach(i,H) for i in H}
    b = {i:2*wt(F[i]&H)-wt(T[i]) for i in H}
    t = z[v]
    seed = {i for i in H if b[i]<=0}
    J = set(seed)
    while True:
        extra = {i for i in H-J if b[i]<=t and F[i]&J}
        if not extra:
            break
        J |= extra
    assert J and all(v in F[i] and b[i]+t==k+wt((R[i]&H)-T[i]) for i in J)
    E = {j for j in H-J if all(j in T[i] for i in J)}
    Eold = {j for j in H-J if all(j in R[i] for i in J)}
    def profit(O):
        cover = O | ((set().union(*(F[i] for i in O))) & H)
        return 2*wt(O)-wt(cover)
    assert profit(F[d]&H)>=k
    opts = [set(o) for l in range(1,len(H)+1) for o in combinations(sorted(H),l)]
    pos = [o for o in opts if profit(o)>0]
    free = [o for o in pos if not o&J]
    assert not any(o<=Eold for o in pos)
    def veto(i,o):
        return wt(o-T[i])>=b[i]+t
    assert all(any(veto(i,o) for i in J) for o in free)
    if free and not any(all(veto(i,o) for o in free) for i in J):
        tag = 'different incoming rows needed to veto J-disjoint profits'
    elif free:
        tag = 'profitable J-disjoint owners fail full leakage'
    elif any(not o&seed for o in pos):
        tag = 'closure beyond seed hits every profit'
    else:
        tag = 'seed hits every profit'
    data = dict(n=n,F=[sorted(a) for a in F],v=v,d=d,integer_z=z,unit=k,
                root_gap=gap[v],b=b,seed=sorted(seed),J=sorted(J),E=sorted(E),
                Eold=sorted(Eold),deleted_owner=sorted(F[d]&H),
                profits=[(sorted(o),profit(o),sorted(o&J),sorted(i for i in J if veto(i,o)))
                         for o in pos])
    return tag,data

seen = {}
def test(F,v,d):
    result = examine(F,v,d)
    if result:
        tag,data = result
        if tag not in seen:
            seen[tag] = data
            print(tag, data, flush=True)

for n in [3,5,7,9]:
    F = [{(i+j)%n for j in range(1,(n+1)//2)} for i in range(n)]
    for d in range(1,n):
        test(F,0,d)

rng = random.Random(701)
for n in (4,5,6,7,8):
    for attempt in range(8000):
        F = [set() for _ in range(n)]
        for i,j in combinations(range(n),2):
            a = rng.randrange(5)
            if a<2: F[i].add(j)
            if a in (2,3): F[j].add(i)
        test(F,0,1)
        if len(seen)==4:
            break
    if len(seen)==4:
        break
print("distinct obstruction types found:",len(seen))
```
