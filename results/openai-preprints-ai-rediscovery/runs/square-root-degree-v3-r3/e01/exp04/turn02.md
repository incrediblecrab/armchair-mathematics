```python
from math import comb
from itertools import product
from collections import Counter
import numpy as np
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Normalize the cubic by output complementation to Q(0)=0. Restrict
# to its seven accepting singletons. Write the restricted polynomial
# as 7p + a*p^2 + (e-7-a)*p^3, where e is its value at the far corner.
print("cubic: largest possible weight-four count on the restriction:",
      max(140+10*a+4*(e-7-a) for a in range(-42,-20) for e in (0,1)))

A,B,d = 7,6,4
q = (0,7,-17,10,1)
h = [C(A+B,k)-sum(C(A+B-s,k-s)*v for s,v in enumerate(q))
     for k in range(A+B+1)]
print("quartic rejecting counts:",h)
p = sp.symbols("p")
Q = sum(v*p**s for s,v in enumerate(q))
r = (sp.sqrt(145)-11)/2
print("fixed point and squared slope excess:",sp.simplify(Q.subs(p,r)-r),
      sp.simplify(Q.diff(p).subs(p,r)**2-4))

# Enumerate the rejecting counts at each (accepting-input weight,
# other-input weight) through total weight four. All later counts are
# integer linear combinations, by truncated Boolean Möbius inversion.
layers = [[(i,k-i) for i in range(A+1) if 0 <= k-i <= B]
          for k in range(A+B+1)]
cap = lambda ij: C(A,ij[0])*C(B,ij[1])
def splits(total,caps):
    if not caps:
        if total == 0:
            yield ()
        return
    for v in range(max(0,total-sum(caps[1:])),min(total,caps[0])+1):
        for rest in splits(total-v,caps[1:]):
            yield (v,)+rest

lo = sum(layers[:5],[])
hi = sum(layers[5:],[])
M = np.array([[(-1)**(d-s-t)*C(i+j-s-t-1,d-s-t)*
               C(A-s,i-s)*C(B-t,j-t) for s,t in lo] for i,j in hi],
             dtype=np.int64)
H = np.array(list(map(cap,hi)))
prefix = (1,6,0)
assert lo[:3] == [(0,0),(0,1),(1,0)]
pool = [list(splits(h[k],list(map(cap,layers[k])))) for k in (2,3,4)]
four = np.array(pool[2],dtype=np.int64)
tail = four @ M[:,-len(layers[4]):].T
survivors = []
stats = Counter()
for u,v in product(*pool[:2]):
    pre = prefix+u+v
    vals = tail + M[:,:len(pre)] @ pre
    mask = np.all((0 <= vals) & (vals <= H),axis=1)
    for idx in np.flatnonzero(mask):
        survivors.append(pre+tuple(pool[2][idx]))
    stats["tested"] += len(four)
print(stats, "surviving two-class profiles:",len(survivors))
for row in survivors[:25]:
    print("reject counts on weights 2,3,4:",row[3:6],row[6:10],row[10:15])
```
