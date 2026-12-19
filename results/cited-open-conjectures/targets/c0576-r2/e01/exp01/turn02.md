```python
import itertools as I
from math import comb
from collections import Counter
import numpy as np

# AG(3,2); central plane T={0,1,2,3}, with binary point labels.
# Perturb all six line weights in T (including the three unmarked edges).
# Allow independent weights on EVERY plane, not just those in the seed.
edges = list(I.combinations(range(4), 2))
perms = [[edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges]
         for p in I.permutations(range(4))]
def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6

# The two noncentral planes through edge i have weights c_i+e_{ij}.
# The seventh group is the single plane parallel to T, with c_6=0.
# Necessarily e>=0 and each group's excess totals at most g=a-h:
# [edge,E] for the first six groups, [empty,E] for the parallel plane.
# Different groups have b_i+b_j<=a (disjoint, or meet in an unmarked line).
# For g<=3 at most one excess per group is >=2. Replacing excess 1 by 0
# changes neither Q nor any of these upper-bound tests and only increases V.
Ds = {}
for g in (1,2,3):
    E = np.array(list(I.product((0,*range(2,g+1)), repeat=7)), dtype=np.int64)
    Ds[g] = (E, C2(E), C3(E).sum(1), E**2, (E**3).sum(1))

stats = {g:Counter() for g in Ds}
sample = {g:[] for g in Ds}
for c0 in I.product(range(5), repeat=6):
    if any(tuple(c0[i] for i in perm)<c0 for perm in perms): continue
    c = np.array((*c0,0), dtype=np.int64)
    # [p,T] and [empty,T], respectively.
    hmin = max(max(sum(c[i] for i,l in enumerate(edges) if p in l) for p in range(4)),
               max(c[i]+c[j] for i,j in I.combinations(range(6),2)
                   if set(edges[i]).isdisjoint(edges[j])))
    cc2 = int(C2(c).sum()); cc_sq = int(c@c)
    for h in range(hmin,13):
        for g,(E,ec2,ec3,esq,ecu) in Ds.items():
            a = h+g
            # Simplification of the supplied LLPP cubic, including all excesses.
            baseQ = C3(a-1)-C3(h)-(g-1)*cc2
            baseV = a**3-h**3-3*g*cc_sq
            Q = baseQ - ec2 @ c - ec3
            V = baseV - 3*(esq @ c) - ecu
            st = stats[g]
            st['central_profiles'] += 1
            st['reduced_profiles'] += len(E)
            idx = np.flatnonzero((Q<0)&(V>0))
            st['negative_positive_volume'] += len(idx)
            if not len(idx): continue
            top2 = np.partition(E[idx]+c, -2, axis=1)[:,-2:]
            idx = idx[top2.sum(1)<=a]
            st['survive_pair_tests'] += len(idx)
            for i in idx[:max(0,8-len(sample[g]))]:
                sample[g].append((c0,h,a,tuple(map(int,E[i])),int(Q[i]),int(V[i])))
for g in Ds:
    print('gap',g,dict(stats[g]),'survivors (c in lex edge order,h,a,e,Q,V):',sample[g])
```
