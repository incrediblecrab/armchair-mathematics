```python
from collections import Counter
import math, time
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In a sharp dual density every long edge chord must saturate. Impose
# those equations directly instead of the mass equation: the two disjoint
# selected half-simplexes recover the mass by integrating complete chords.
def search(n,limit):
    ts=time.monotonic()
    keys=[p for p in combinations_with_replacement(range(n),4) if n-3<=sum(p)<n]
    idx={p:i for i,p in enumerate(keys)}
    N=len(keys)
    def col(*p): return idx[tuple(sorted(p))]
    eq,ub=[],[]
    for a in range(n):
        for b in range(a,n-a):
            for j in range(3):
                L=n-a-b-j
                if L<=0: continue
                row=Counter(col(i,L-1-i,a,b) for i in range(L))
                forced=(a+b<n//2 and a+b+j<=n//2)
                (eq if forced else ub).append((row,n))
    for P in range(n+1):
        for Q in range(min(P,n-P)+1):
            t=P
            row=Counter()
            while t<n-Q:
                v=min(n-Q,t+(2 if (t-P)%2==(t-n-Q)%2==0 else 1))
                w=t+v
                row[col((w+2*P)//4,(w-2*P)//4,
                        (2*n-w+2*Q)//4,(2*n-w-2*Q)//4)]+=v-t
                t=v
            row[N]=-n
            ub.append((row,0))
    def matrix(rows):
        I,J,V=[],[],[]
        for i,(r,b) in enumerate(rows):
            I.extend([i]*len(r)); J.extend(r); V.extend(r.values())
        return coo_matrix((V,(I,J)),shape=(len(rows),N+1)).tocsr()
    A,B=matrix(eq),matrix(ub)
    x=linprog([0]*N+[1],A_ub=B,b_ub=[b for _,b in ub],
              A_eq=A,b_eq=[b for _,b in eq],bounds=(0,None),method="highs",
              options={"time_limit":limit})
    print("n",n,"vars",N,"status",x.status,"time",round(time.monotonic()-ts,2),
          "midpoint cap",x.fun,flush=True)
    if x.success:
        M=sum(x.x[i]*(4 if n-sum(p)==2 else 1)*
              (24//math.prod(math.factorial(k) for k in Counter(p).values()))
              for i,p in enumerate(keys))/n**3
        assert abs(M-1.5)<1e-7
        return x.fun
start=time.monotonic()
for n in (30,36,40,42,48,54,60,64):
    left=280-(time.monotonic()-start)
    if left<5: break
    ans=search(n,min(left,70))
    if ans is not None and ans<math.sqrt(2)-1e-8: break
```
