```python
from itertools import product
from math import comb
import numpy as np

# Test every lift of the compatible packet obstruction, not just the previously
# counted lift. Keep all old packets; use only leftovers for the additional ones.
# A lost packet consumes 8 of the total deficit 9, so every remainder is >=6.
E = np.eye(5, dtype=int)
u = E[3] + E[4]
zero = tuple(0*u)
H = [*E, *(u-E[i] for i in range(3))]
types = [(zero,7), (tuple(u),6)] + [(tuple(h),7) for h in H]
R = np.zeros((41,)+(8,)*5, dtype=bool)
R[(0,)+zero] = True
axes = tuple(range(1,6))
for h,m in types:
    old = R.copy()
    for d in range(1,m+1):
        R[d:] |= np.roll(old[:-d], tuple(d*x for x in h), axis=axes)
assert not R[(8,)+zero] and not R[(40,)+zero]
print("Base support sizes at lengths 6,7,8,38,39,40:",
      [int(R[t].sum()) for t in (6,7,8,38,39,40)])

# Any two formal labels h,h' in a repeated residue yield a new disjoint packet
# of (8-d) leftovers of h and d leftovers of h', d=2,...,6. Its divided sum is
# h+d*delta mod 8, where delta=(h'-h)/8 mod 8. There is one such pair at 0
# and one at u. First ask which differences escape EVERY one-packet choice.
V = np.array(list(product(range(8),repeat=5)), dtype=np.int16)
def has_new(s,k):
    idx = tuple((-s.T)%8)
    return R[8-k][idx] | R[40-k][idx]
surv = []
for h in (np.zeros(5,dtype=int),u):
    ok = np.ones(len(V),dtype=bool)
    trace = []
    for d in (4,2,6,3,5):
        ok &= ~has_new(h+d*V,1)
        trace.append((d,int(ok.sum())))
    print("new packet over", tuple(map(int,h)), "surviving deltas:", trace)
    surv.append(V[ok])
# Test two packets together, enumerating all differences without imposing any
# quotient-map restriction (a stronger test). Chunk the second side if needed.
A,B = surv
if len(A)*len(B) <= 5000000:
    n=0
    sample=[]
    for a in A:
        bb=B
        for d,e in product((4,2,6,3,5),repeat=2):
            if not len(bb):
                break
            bb=bb[~has_new(u+d*a+e*bb,2)]
        n+=len(bb)
        sample+= [(a.tolist(),b.tolist()) for b in bb[:max(0,4-len(sample))]]
    print("Pairs of lift differences surviving all mixed-packet choices:", n, sample)
else:
    print("Two-packet test not run:",len(A)*len(B),"difference pairs")
```
