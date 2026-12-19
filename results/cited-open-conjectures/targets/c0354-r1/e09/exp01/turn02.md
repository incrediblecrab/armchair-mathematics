```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np

def katona(m):
    r = m - m % 2
    return (1 << (m-r))*sum(comb(r,j) for j in range((r+12)//2,r+1))

P = max(katona(m)*katona(61-m) for m in range(12,50))
T = np.array([sum(comb(24,j) for j in range(i,25)) for i in range(26)], dtype=np.int64)

def search(d):
    # A profile (x,c,y) has x left outer ones, central count vector c,
    # and y right outer zeros. Fold to x >= 24-y by sorting the two outer
    # one-counts. Convex rearrangement increases all four pair minima.
    # Colliding mirror profiles cannot coexist: their directed difference
    # gets zero from the outer blocks and at most six from the same trace.
    D = np.array(d)
    C = np.array(list(product(*(range(k+1) for k in d))),dtype=np.int16)
    M = len(C)
    cw = np.array([prod(comb(k,int(z)) for k,z in zip(d,c)) for c in C], dtype=np.int64)
    s = C[:,None,:]+C[None,:,:]-D
    I = np.maximum(s,0).sum(2)
    O = np.maximum(-s,0).sum(2)
    U = np.maximum(C[:,None,:]-C[None,:,::-1],0).sum(2)
    X = 21-C[:,:len(d)//2].sum(1)
    Y = 21-(D[len(d)//2:]-C[:,len(d)//2:]).sum(1)
    base = int((cw*T[X]*T[Y]).sum())
    assert 2*base == P
    rec = []
    exceptional = []
    survivors = 0
    for i,c in enumerate(C):
        for x,y in product(range(25),repeat=2):
            if x+y < 24:
                continue
            if (max(0,2*x-24)+max(0,24-2*y)+I[i,i] < 12 or
                max(0,24-2*x)+max(0,2*y-24)+O[i,i] < 11 or
                abs(x+y-24)+U[i,i] < 12):
                continue
            survivors += 1
            if min(x,y)<12:
                exceptional.append((i,x,y))
                continue
            if x>=X[i] and y>=Y[i]:
                continue
            # Saturate this trace to the rectangle [x,24] x [y,24].
            # Its southwest corner is its worst member in the oriented sector.
            add = int(cw[i]*(T[x]*T[y]-T[max(x,X[i])]*T[max(y,Y[i])]))
            k = np.maximum.reduce([X,36-x-I[i],36-y-U[:,i]]).clip(max=25)
            l = np.maximum.reduce([Y,35-y-O[i],36-x-U[i]]).clip(max=25)
            kept = int((cw*T[k]*T[l]).sum())
            loss = base-kept
            assert loss>0 and add>0
            rec.append((i,x,y,add,loss,k.astype(np.int8),l.astype(np.int8)))
    def label(r):
        return (tuple(map(int,C[r[0]])),r[1],r[2],r[3],r[4])
    best = max(rec,key=lambda r:r[3]-r[4])
    bytrace = {}
    for r in rec:
        i = r[0]
        if i not in bytrace or r[3]*bytrace[i][4]>r[4]*bytrace[i][3]:
            bytrace[i]=r
    ratios = sorted((Fraction(r[3],r[4]) for r in bytrace.values()),reverse=True)
    total = Fraction()
    ksafe = 0
    for j,z in enumerate(ratios,1):
        total += z
        if total>1: break
        ksafe=j
    print("blocks",(24,*d,24),"central traces",M,"folded self-compatible orbits",survivors,
          "exceptional",[(tuple(map(int,C[i])),x,y) for i,x,y in exceptional],flush=True)
    print("nontrivial rectangles",len(rec),"best singleton rectangle (trace,min x,min y,added,deleted)",
          label(best),"net",best[3]-best[4],"max add/loss",str(ratios[0]),
          "safe number of nonexceptional traces by ratio sum",ksafe,flush=True)

    # Exhaust all two-trace rectangle exchanges. Prune only when their summed
    # additions cannot pay even the larger individual deletion. The cost for
    # survivors is computed from the actual union, not the summed costs.
    order = sorted(rec,key=lambda r:-r[3])
    adds = np.array([r[3] for r in order],dtype=np.int64)
    losses = np.array([r[4] for r in order],dtype=np.int64)
    ids = np.array([r[0] for r in order])
    screen = feasible = 0
    top = None
    for a,r in enumerate(order):
        i,x,y,ar,lr,kr,jr = r
        other = np.flatnonzero((ar+adds[a+1:]>np.maximum(lr,losses[a+1:])) &
                               (ids[a+1:]!=i)) + a+1
        screen += len(other)
        for b in other:
            t=order[b]
            j,v,w,at,lt,kt,jt=t
            if min(x+v+I[i,j]-36, y+w+O[i,j]-35,
                   x+w+U[i,j]-36, v+y+U[j,i]-36)<0:
                continue
            feasible+=1
            loss = base-int((cw*T[np.maximum(kr,kt)]*T[np.maximum(jr,jt)]).sum())
            gain = ar+at-loss
            if top is None or gain>top[0]:
                top=(gain,label(r),label(t),ar+at,loss)
    print("two distinct traces: pairs passing strict-gain screen, compatible, best among screened:",
          screen,feasible,top,flush=True)

for d in ((5,1,1,5),(4,1,1,1,1,4)):
    search(d)
```
