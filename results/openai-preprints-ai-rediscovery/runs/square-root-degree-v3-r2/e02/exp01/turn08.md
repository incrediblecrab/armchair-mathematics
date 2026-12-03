```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Drop all symmetry assumptions on the truth table. For each integer weight
# vector and candidate squared load D, forbidden characters have expectation
# zero against f. Thus any rational y gives the rigorous upper certificate
#   E[f L] <= E|L - sum_{forbidden S} y_S chi_S|.
# Round this bound down to the actual weighted-singleton lattice.
def search(n, maxw, seconds):
    start = time.monotonic()
    N = 1 << (n-1)
    odd = np.array([s for s in range(2*N) if s.bit_count()%2])
    inc = ((odd[:,None] >> np.arange(n)) & 1).astype(np.int64)
    size = inc.sum(axis=1)
    parity = np.array([x.bit_count()%2 for x in range(N)])
    A = 1-2*parity[(odd[:,None]&np.arange(N))]
    single = A[size==1]
    shapes = [w for w in it.combinations_with_replacement(range(1,maxw+1),n)
              if math.gcd(*w)==1]
    shapes.sort(key=lambda w:(max(w),sum(w),w))
    count = Counter()
    open_cases = []
    for wt in shapes:
        if time.monotonic()-start > seconds: break
        w = np.array(wt)
        L = w@single
        load = inc@(w*w)
        levels = sorted(set(map(int,load)),reverse=True)
        cap = int(np.abs(L).sum())  # upper numerator over N
        unresolved = []
        for D in levels:
            if cap*cap <= D*N*N: continue
            allow = load<=D
            if max(size[allow])<=3:
                count["cubic tail"]+=1
                break
            F = A[~allow]
            if not len(F):
                raise AssertionError("full support already handled by Cauchy")
            # A singleton b_i is an average of the integer-valued discrete
            # derivative. Its degree is <= max{|S|-1:i in S, load(S)<=D}.
            # In {0,1} variables all its multilinear coefficients are
            # integers (finite differences), so this gives its denominator.
            step = 0
            for i,a in enumerate(w):
                degs = size[allow & (inc[:,i]==1)]
                if len(degs):
                    step = math.gcd(step,int(a)*(N >> (int(max(degs))-1)))
            if not step: break
            cap -= cap%step
            if cap*cap <= D*N*N:
                count["lattice only"]+=1
                continue
            sol = linprog(-L,A_eq=F,b_eq=np.zeros(len(F)),bounds=(-1,1),method="highs")
            assert sol.success
            Q = 1<<20
            y = np.rint(-Q*sol.eqlin.marginals).astype(np.int64)
            upper = int(np.abs(Q*L-y@F).sum())//Q
            cap = min(cap,upper-upper%step)
            if cap*cap<=D*N*N:
                count["exact dual"]+=1
            else:
                unresolved.append((D,cap,N,step,len(F)))
        count["weight vectors"]+=1
        if unresolved:
            count["open weight vectors"]+=1
            count["open loads"]+=len(unresolved)
            open_cases.append((wt,unresolved))
    print("n",n,"weights up to",maxw,"of",len(shapes),"primitive vectors:",
          dict(count),"seconds",round(time.monotonic()-start,1),flush=True)
    for row in open_cases[:10]: print("  unresolved",row,flush=True)
    return open_cases

r7 = search(7,7,55)
r8 = search(8,5,85)
r9 = search(9,4,100)
```
