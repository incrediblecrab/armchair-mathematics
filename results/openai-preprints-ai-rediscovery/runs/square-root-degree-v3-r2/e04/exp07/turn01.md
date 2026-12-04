```python
from itertools import product
from math import comb
from collections import Counter
import numpy as np

# p,q,r are 16 times the two exceptional singletons and the sum of
# the ordinary singletons.  Include even rows and unbalanced functions.
# Use the reported 17/8 bound, and treat n >= 8 (m >= 6).
T = np.array([(p,q,r) for p in range(1,16) for q in range(1,17-p)
              for r in range(6,35-p-q)], dtype=np.int64)
p,q,r = T.T
sq = T*T
def caps(J):
    return [(int(e&1 != 0),int(e&2 != 0),j) for e,j in enumerate(J) if j>=0]

def pass_weights(J,N=8):
    # For any convex combination (a,b,c) of the cap rows,
    # (p H + q K + r)^2 <= D*(p^2/a + q^2/b + r^2/c).
    # Round the reciprocals UP, so every elimination is exact.
    rows = caps(J)
    weights = [(a,b,c,N-a-b-c) for a in range(N+1)
               for b in range(N+1-a) for c in range(N+1-a-b)]
    rows = np.array(rows + [rows[-1]]*(4-len(rows)), dtype=np.int64)
    V = np.array(weights,dtype=np.int64) @ rows
    V = np.unique(V[np.all(V>0,axis=1)],axis=0)
    S = 2**18
    W = (N*S+V-1)//V
    mask = np.ones(len(T),dtype=bool)
    for w in W:
        ix = np.flatnonzero(mask)
        if not len(ix): break
        mask[ix] = sq[ix] @ w > 256*S
    return mask

def scan():
    stats = Counter()
    survivors = {}
    for j0,j1,j2,j12 in product(range(1,6),range(5),range(5),range(-1,4)):
        if j1<j2: continue
        J=(j0,j1,j2,j12)
        d=max(j0,1+j1,1+j2,2+j12)
        d1=max(1+j1,2+j12 if j12>=0 else 0)
        d2=max(1+j2,2+j12 if j12>=0 else 0)
        do=max([j0]+[j+e.bit_count() for e,j in enumerate(J) if j>=1])
        gp,gq,gr=2**(5-d1),2**(5-d2),2**(5-do)
        # 2^(1-d_i) granularity from expanding the integer 0/1
        # multilinear polynomial in sign variables. This also applies
        # when even Walsh coefficients are present.
        mask=((p%gp==0)&(q%gq==0)&(r%gr==0)&(r>=6*gr))
        if j1==j2: mask &= p>=q
        idx=np.flatnonzero(mask)
        if not len(idx): continue
        stats['profiles before weight test']+=1
        stats['triples before weight test']+=len(idx)
        idx=np.flatnonzero(mask & pass_weights(J))
        if not len(idx): continue
        stats['profiles after weight test']+=1
        stats['triples after weight test']+=len(idx)
        items=[]
        for i in idx:
            P,Q,R=map(int,T[i])
            for m in range(6,R//gr+1):
                # The least sum of squares of m positive gr-multiples
                # with sum R is obtained by making them as equal as possible.
                u,v=divmod(R//gr,m)
                if P*P+Q*Q+gr*gr*((m-v)*u*u+v*(u+1)**2)>256: continue
                items.append((P,Q,R,m))
        if items: survivors[J]=items
    print(dict(stats))
    print("after integer Bessel: profiles, (profile,triple,m) =",len(survivors),
          sum(map(len,survivors.values())))
    print("by degree:", Counter(max(j+e.bit_count() for e,j in enumerate(J) if j>=0)
                                 for J in survivors))
    print("by j0:",Counter(J[0] for J in survivors))
    print("sample:",[(J,len(I),I[0]) for J,I in list(survivors.items())[:12]])
    return survivors
survivors=scan()
```

