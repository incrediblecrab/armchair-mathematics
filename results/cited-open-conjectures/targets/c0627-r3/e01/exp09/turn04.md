```python
from itertools import product, combinations
from collections import Counter
import numpy as np

def digits(r):
    return np.array(list(product(range(3), repeat=r)), dtype=np.int16)

def code(x):
    return (x % 3) @ (3**np.arange(x.shape[-1]-1, -1, -1, dtype=np.int32))

def shears(r):
    P = list(combinations(range(r), 2))
    H = np.zeros((3**len(P), r, r), dtype=np.int16)
    d = digits(len(P))
    for j,(i,k) in enumerate(P):
        H[:,k,i] = d[:,j]
    return H

def upper_table(X, F):
    # Table[puncture, v, s]: y,z in [0,2]^r, z=v-yF mod 3,
    # |y|+|z|=s. Puncturing excludes y_last=2.
    n,r = X.shape
    s = (X[:,None,:] - (X@F)[None,:,:]) % 3
    s = s.sum(2) + X.sum(1)
    T = np.zeros((2,n,4*r+1), dtype=bool)
    ids = np.arange(n)[:,None]
    T[0,ids,s] = True
    T[1,ids,s[:,X[:,-1]<2]] = True
    return T

def five():
    r = 5
    X,H = digits(r),shears(r)
    T = upper_table(X, -np.eye(r, dtype=np.int16))[0]
    ids = np.arange(len(H))
    used = Counter()
    # F=-I+3H mod 9. Low counts x in both bases and high counts y,z
    # force z=y-xH mod 3. Hits are exact witnesses of length 45.
    for x in sorted(X, key=lambda x:(abs(6-int(x.sum())),tuple(x))):
        s = 45-2*int(x.sum())
        if s%3:
            continue
        hit = T[code(-(x@H[ids])), s//3]
        if hit.any():
            used[int(x.sum())] += int(hit.sum())
            ids = ids[~hit]
    print("r5 q9, F=-I+3H, tested",len(H),"body failures",len(ids),
          "first failure matrices H",H[ids[:3]].tolist(),
          "certificates by low-digit sum",sorted(used.items()),flush=True)
    # A nonnegative count a<=q-1 scales to 3a+d inside [0,3q-1]
    # when d in [-2,2] and d=0 if a=0. Check the simultaneous correction
    # needed to lift these certificates to F'=-I+qH mod 3q.
    checked = 0
    for x in X:
        if x.sum()%3:
            continue
        d = x.copy()
        nz = np.flatnonzero(x)
        d[nz[:int(x.sum())//3]] -= 3
        assert d.sum()==0 and np.array_equal(d%3,x)
        assert np.all(d[x==0]==0) and max(abs(d))<=2
        checked += 1
    print("balanced low-digit corrections verified",checked,flush=True)

def four():
    r = 4
    X,H = digits(r),shears(r)
    total3bad = total9bad = total9intactbad = 0
    first = []
    bysign = {}
    for signs in product((1,-1), repeat=r):
        bad3 = bad9 = bad9intact = 0
        for F in H+np.diag(signs):
            T = upper_table(X,F)
            if T[0,0,12]:
                # A length-12 intact body witness triples to length 36
                # even with the split cap 7 on the last F direction.
                continue
            bad3 += 1
            def unresolved(ids, split):
                for x in X:
                    t0 = x@F
                    c0 = -t0 % 3
                    s = 36-int(x.sum()+c0.sum())
                    if s%3 or s//3 > 4*r:
                        continue
                    v = -(t0+c0)//3 - x@H[ids]
                    hit = T[int(split and x[-1]==2),code(v),s//3]
                    ids = ids[~hit]
                    if not len(ids):
                        break
                return ids
            ids = unresolved(np.arange(len(H)),True)
            bad9 += len(ids)
            if len(ids):
                ii = unresolved(ids,False)
                bad9intact += len(ii)
                if len(first)<3:
                    first.append((F.tolist(),(F+3*H[ids[0]]).tolist(),
                                  len(ids),len(ii)))
        bysign[signs]=(bad3,bad9,bad9intact)
        total3bad += bad3
        total9bad += bad9
        total9intactbad += bad9intact
    print("r4 q3 intact body failures",total3bad,"of",16*3**6,
          "r4 q9 punctured body failures",total9bad,"of",16*9**6,
          "q9 intact body failures",total9intactbad,
          "breakdown (q3 intact,q9 split,q9 intact)",bysign,
          "first unresolved fibers",first,flush=True)

five()
four()
```
