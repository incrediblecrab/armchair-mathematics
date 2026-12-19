```python
import numpy as np
from collections import Counter

# If the core labels do not affinely span C9^5, the augmented map is not
# onto. After quotienting by a free rank-four kernel summand K, its
# remaining kernel contains an order-three element. In systematic
# coordinates this element is (0,3v) modulo K, for v != 0 of digit sum
# 0 mod 3. Enforce avoidance simultaneously in K and K +/- (0,3v).
reps = {
    0:[0,0,0,0,0,80], 2:[0,0,0,0,2,78], 3:[0,0,0,0,4,76],
    4:[0,0,0,0,8,72], 16:[0,0,0,2,6,72], 71:[0,0,2,6,18,54],
    166:[1,3,9,27,80,80]
}
p=3**np.arange(6)
b=(np.arange(729)[:,None]//p%3).astype(np.int16)
u=b[:81,:4]
f=b[b.sum(1)%3==0]
fpack=f@p
negf=np.searchsorted(fpack,((-f)%3)@p)
minusu=((-u)%3)@p[:4]
lhs=np.flatnonzero(np.arange(81)<minusu)
vlist=np.flatnonzero(np.arange(243)<negf)
assert len(lhs)==40 and len(vlist)==121
for i,rep in reps.items():
    A=(np.array(rep)[None,:]//p[:4,None]%3).astype(np.int16)
    A[:,-1]+=3*((-(1+A.sum(1))//3)%3)
    ua=u@A
    wt=((ua[None,:,:]+b[:,None,:])%3).sum(2)+u.sum(1)
    mask=np.bitwise_or.reduce(1<<wt,axis=1)
    target=(45-wt[0])//3
    synd=((ua[:,None,:]//3+f[None,:,:])%3)@p
    avoid=((mask[synd]>>target[:,None])&1)==0
    pair=avoid & avoid[minusu][:,negf]
    survivors=[]
    hist=Counter()
    for vi in vlist:
        plus=np.searchsorted(fpack,((f+f[vi])%3)@p)
        minus=np.searchsorted(fpack,((f-f[vi])%3)@p)
        if not (pair[0,vi] and pair[0,0]):
            hist["torsion hit"]+=1
            continue
        enlarged=pair & pair[:,plus] & pair[:,minus]
        m=int(enlarged[lhs].sum(1).min())
        hist[m]+=1
        if m: survivors.append((int(fpack[vi]),m))
    print("class",i,"additional kernel lines by obstruction/minimum domain",dict(hist),
          "surviving (packed v, domain size)",survivors)
```
