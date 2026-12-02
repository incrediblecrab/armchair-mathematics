```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# For two signed diagonals X,Y, force delta_1=0. Then j=-i mod q,
# and the remaining coordinates only see i*(X-Y), not X and Y separately.
# Sign reversals of individual axes allow |X_a-Y_a|_q in [0,q//2].
def experiment(q,r):
    h,L = q//2,q*r
    U = np.array(list(product(range(h+1),repeat=r-1)),dtype=np.int16)
    full = (1<<len(U))-1
    R = np.array([np.minimum((t*U)%q,(-t*U)%q) for t in range(h+1)])
    signed = [(i,j) for i in range(1-q,q) for j in range(1-q,q)
              if (i+j)%q==0]
    totals = Counter()
    histogram = Counter()
    first = []
    for tail in combinations_with_replacement(range(q),r-1):
        m = np.array(tail)
        M = 1+sum(tail)
        T = 2*L-r-2*M
        if not 0<=T<=4*(q-1):
            continue
        totals["sorted axis profiles"] += 1
        # Tabulate axis feasibility as a bit set of difference vectors U.
        # D is the minimum norm for the stated parity, with axis 1 balanced.
        admissible=(R<=m).all(axis=2)
        shortest=R.sum(axis=2)
        change=np.where(q-R<=m,q-2*R,1000).min(axis=2)
        memo={}
        def cover(t,p,lim):
            key=t,p,lim
            if key not in memo:
                ok=admissible[t] & (shortest[t]+((shortest[t]-p)%2)*change[t]<=lim)
                memo[key]=int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
            return memo[key]
        for a,b,c in product(range(q),repeat=3):
            e=T-a-b-c
            if not 0<=e<q:
                continue
            totals["axis and signed-cap profiles"]+=1
            ok=0
            for i,j in signed:
                if not (-b<=i<=a and -e<=j<=c):
                    continue
                C=abs(i)+abs(j)
                J=min(a-max(i,0),b-max(-i,0))+min(c-max(j,0),e-max(-j,0))
                lim=min(L-C, C+2*J+2*M-L)
                t=min(i%q,(-i)%q)
                ok |= cover(t,(L-C)%2,lim)
                if ok==full:
                    break
            missing=full^ok
            n=missing.bit_count()
            totals["difference/cap cases"]+=len(U)
            totals["unresolved with first axis balanced"]+=n
            histogram[n]+=1
            if n and len(first)<3:
                u=U[(missing&-missing).bit_length()-1]
                first.append(((1,)+tail,(a,b,c,e),u.tolist()))
    print("q,r",q,r,dict(totals),"miss count per cap profile",sorted(histogram.items())[:25],
          "first residuals",first,flush=True)

experiment(9,5)
experiment(9,7)
```
