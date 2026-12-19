```python
from itertools import combinations, islice, product
from collections import Counter
from math import comb
import numpy as np

# Rank 6: translate the doubles into W. Omit four singles and no spare
# copies. Their projected sum in G/W must equal the sum of all 13 singles.
# The resulting distinct targets in W are tested against Uplus, whose
# complement has size at most two by turn 5.
four_bounds = Counter()
worst = None
for a in range(14):
    for b in range(14-a):
        m = (a, b, 13-a-b)
        target = (m[1]+2*m[2]) % 3
        best = 0
        for u,v,w in product(range(5), repeat=3):
            s = (u,v,w)
            if sum(s)!=4 or (v+2*w)%3!=target or any(i>j for i,j in zip(s,m)):
                continue
            # Within a partially selected fibre of distinct sites, fix
            # either all but one selected site or all but one omitted site.
            # Varying that last site gives distinct sums in the target coset.
            lb = max([1]+[max(j-i+1,i+1) for i,j in zip(s,m) if 0<i<j])
            best = max(best,lb)
        four_bounds[best] += 1
        if worst is None or best<worst[0]:
            worst = (best,m,target)
assert sum(four_bounds.values())==105
print("rank 6: all labelled singleton fibre profiles, by guaranteed number of",
      "distinct four-sums in the required coset:",sorted(four_bounds.items()),
      "worst (bound, profile, target):",worst,flush=True)
assert min(four_bounds)>2

# Rank 5: every independent matching has H=W. Translate D into W, so
# the projected remainder is the projected 13 singles plus two zeros.
# Compute the exact INDEXED four-omission coefficient for each profile.
F = np.array([(i%3,i//3) for i in range(9)],dtype=np.int16)
p = np.array([1,3],dtype=np.int16)
sub = ((F[None,:,:]-F[:,None,:])%3)@p
hist = Counter()
least = None
bars = combinations(range(21),8)
while batch := list(islice(bars,4096)):
    r = np.diff(np.pad(np.array(batch,dtype=np.int16),((0,0),(1,1)),
                       constant_values=((-1,21),(-1,21))),axis=1)-1
    assert np.all(r.sum(axis=1)==13)
    n = len(r)
    cumul = r.cumsum(axis=1)
    dp = np.zeros((n,5,9),dtype=np.int16)
    dp[:,0,0],dp[:,1,0],dp[:,2,0] = 1,2,1
    for pos in range(13):
        x = (pos>=cumul).sum(axis=1)
        dp[:,1:,:] += np.take_along_axis(dp[:,:-1,:],sub[x,None,:],axis=2)
    assert np.all(dp[:,4,:].sum(axis=1)==comb(15,4))
    t = ((r@F)%3)@p
    counts = dp[np.arange(n),4,t]
    hist.update(map(int,counts))
    i = int(counts.argmin())
    if least is None or counts[i]<least[0]:
        least = (int(counts[i]),r[i].tolist(),int(t[i]))
assert sum(hist.values())==comb(21,8) and min(hist)>0
print("rank 5: projected singleton profiles",sum(hist.values()),
      "zero coefficients",hist[0],"min and max indexed omission counts",
      (min(hist),max(hist)),"profiles attaining minimum",hist[min(hist)],
      "minimum example (count, singleton profile, target):",least,flush=True)

# The shared-edge repair works in every rank: in the exterior basis
# AB,AC,BC with origin the shared vertex, these are the three pairings
# of 0,A,B,C. An unused fourth vertex therefore removes one overlap.
u,v,w = ((-1,1,0),(1,0,1),(0,1,-1))
det = (u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])
       +u[2]*(v[0]*w[1]-v[1]*w[0]))
assert det%3
print("shared-edge repair determinant:",det,"modulo 3:",det%3)

# h<=4: a maximal projected zero-sum subsequence of the singles leaves
# at most D(C_3^(7-h))-1=2(7-h) unused. Check every possible retained
# length: unused indexed doubles must pad it to 21-2h.
for h in range(5):
    lengths = range(max(0,13-2*(7-h)),14)
    pads = [21-2*h-s for s in lengths]
    assert 0<=min(pads)<=max(pads)<=22-4*h
    print("rank",h,"retained singles",(min(lengths),max(lengths)),
          "required padding",(min(pads),max(pads)),"available",22-4*h)
```
