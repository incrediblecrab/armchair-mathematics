```python
from collections import defaultdict
from itertools import permutations
from time import monotonic
import numpy as np

# Eliminate r rather than truncate it. In P^R/R!, the residual counts of
# ut, u, 1 are independent factorial kernels 1/n!. In a pair of W terms
# with fixed combined (u,t) loads, each combined residual count N is fixed.
# The paired kernel is binom(N,(N+delta)/2)/N!, decreasing in |delta|.
# Nonnegative rectangular prefix masses thus suffice simultaneously for all r.
axes = "acust"
words = (("", "a", "u", "au", "ut"),
         ("", "c", "s", "su"),
         ("", "a", "t", "c", "ca", "ct", "st"),
         ("", "a", "t", "st"))
terms = [[tuple(w.count(v) for v in axes) for w in ws] for ws in words]

def table(powers):
    W = {(0,)*5: 1}
    for power, factor in zip(powers, terms):
        for _ in range(power):
            V = defaultdict(int)
            for key, coef in W.items():
                for off in factor:
                    V[tuple(x+y for x,y in zip(key,off))] += coef
            W = V
    slices = defaultdict(lambda: defaultdict(list))
    for (i,k,l,m,h), val in W.items():
        slices[i,m][k].append((l,h,val))
    return slices, sum(W.values())

def prefix_test(powers, full=True):
    slices, mass = table(powers)
    dtype = np.int64 if mass**2 < 2**63 else object
    groups = boxes = fails = 0
    first = None
    for (i,m), layer in slices.items():
        for k in range(1,max(layer)):
            if not layer.get(k-1) or not layer.get(k+1):
                continue
            data = defaultdict(lambda: defaultdict(int))
            for shift,sign,left,right in ((2,-1,layer[k-1],layer[k+1]),
                                          (0,1,layer.get(k,[]),layer.get(k,[]))):
                for l1,h1,w1 in left:
                    for l2,h2,w2 in right:
                        # Parities are fixed within each group, so //2 loses no bins.
                        dl,dh = l1-l2,h1-h2
                        point = (abs(dh+shift)//2, abs(dl-dh-shift)//2,
                                 abs(dl-shift)//2)
                        data[l1+l2,h1+h2][point] += sign*w1*w2
            for (L,H), bucket in data.items():
                groups += 1
                if min(bucket.values()) >= 0:
                    continue
                shape = tuple(max(q[j] for q in bucket)+1 for j in range(3))
                arr = np.zeros(shape,dtype=dtype)
                for q,v in bucket.items():
                    arr[q] = v
                for j in range(3):
                    np.cumsum(arr,axis=j,out=arr)
                boxes += arr.size
                neg = arr < 0
                if np.any(neg):
                    fails += 1
                    if first is None:
                        q = tuple(map(int,np.argwhere(neg)[0]))
                        first = ((i,k,m),(L,H),q,int(arr[q]))
                    if not full:
                        return groups,boxes,fails,first
    return groups,boxes,fails,first

cases = [(1,3,2,1),(2,1,3,2),(1,5,4,2),(3,2,5,1),(0,5,7,1),
         (1,6,4,2),(2,4,7,1),(1,8,2,3),(1,5,5,1)]
cases += list(permutations((1,2,3,4)))
start = monotonic()
passed = []
failed = []
for ix,powers in enumerate(cases):
    if monotonic()-start > 230:
        break
    g,b,f,w = prefix_test(powers,full=(ix<2))
    if f:
        failed.append(powers)
    else:
        passed.append(powers)
    print("A,D,E,F",powers,"groups,nontrivial boxes,bad groups visited",g,b,f,
          "first bad (i,k,m),(sum u,sum t),half-distance bounds,deficit:",w,flush=True)
print("All-r certificates:",passed)
print("Inconclusive prefix tests (not counterexamples):",failed)
```
