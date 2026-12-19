```python
from itertools import product, combinations
from math import comb
from collections import Counter
import numpy as np

q = 8
V = list(product(range(2), repeat=3))
# For n copies above a vertex, which even sizes always admit tag sum zero?
safe = []
for n in range(q+2):
    possible_for_all = set(range(0,n+1,2))
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                m = (a,b,c,n-a-b-c)
                sums = {sum(x) for x in product(*(range(k+1) for k in m))
                        if (x[1]+x[3])%2 == (x[2]+x[3])%2 == 0}
                possible_for_all &= sums
    assert possible_for_all == set(range(0,max(possible_for_all)+1,2))
    safe.append(max(possible_for_all)//2)
print("guaranteed half-capacity by vertex population 0..9:",safe)
# A projected selection of 2*s_v terms above vertex v has the right
# length and coordinates iff sum s=12 and sum s*v vanishes modulo 4.
grid = np.indices((5,)*8,dtype=np.int8).reshape(8,-1).T
good = (grid.sum(axis=1)==12) & np.all((grid@np.array(V))%4==0,axis=1)
witness = grid[good]
reach = good.reshape((5,)*8).copy()
for i in range(8):
    np.maximum.accumulate(reach,axis=i,out=reach)
print("projected even selection vectors:",len(witness))
# n_v >=10 already gives an 8-zero at v (also check every 10-term tag
# profile explicitly). Lemma 2.1 twice then gives a 24-zero at length 47.
for a in range(11):
    for b in range(11-a):
        for c in range(11-a-b):
            m=(a,b,c,10-a-b-c)
            assert any(sum(x)==8 and (x[1]+x[3])%2==(x[2]+x[3])%2==0
                       for x in product(*(range(k+1) for k in m)))
# Exhaust all labeled vertex population vectors of length 47 with n_v<=9.
# The seven or fewer odd populations specify the lift from floor(n_v/2).
tallies = Counter()
ex = {}
hardest = Counter()
for d in (1,3,5,7):
    b = grid[grid.sum(axis=1)==(47-d)//2]
    baseok = reach[tuple(b.T)]
    for subset in combinations(range(8),d):
        n = b*2
        n[:,subset] += 1
        u = np.asarray(safe)[n]
        robust = reach[tuple(u.T)]
        key = (d,"populations", "no even projection", "no per-vertex guarantee")
        tallies[d] += np.array([len(n),np.count_nonzero(~baseok),
                                np.count_nonzero(~robust)],dtype=np.int64)
        if (~baseok).any():
            ex.setdefault(("even",d),n[np.flatnonzero(~baseok)[0]].tolist())
            for row in n[~baseok]:
                hardest[tuple(sorted(map(int,row)))] += 1
        if (~robust).any():
            ex.setdefault(("robust",d),n[np.flatnonzero(~robust)[0]].tolist())
print("by odd vertex populations: total / no even projection / no universal per-vertex witness")
for d,row in sorted(tallies.items()):
    print(d,row.tolist())
print("failure examples:",ex,"even-failure population shapes:",hardest.most_common(12))
# What is the greatest population sum a failed effective half-capacity
# vector can support when exactly j vertices have unrestricted tags and
# the rest are monochromatic? Only gains over the mono baseline matter.
bad = grid[~reach.ravel()].astype(int)
mono_max = np.arange(5)*2+1
mixed_max = np.array([max((n for n,h in enumerate(safe) if h==v),default=-1000)
                      for v in range(5)])
gains = np.sort((mixed_max-mono_max)[bad],axis=1)[:,::-1]
totals = mono_max[bad].sum(axis=1)
for j in range(9):
    if j:
        totals = totals+gains[:,j-1]
    ix = np.argmax(totals)
    print("mixed vertices / greatest length missed by sufficient test / half-caps:",
          j,int(totals[ix]),bad[ix].tolist())
```
