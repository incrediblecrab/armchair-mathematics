```python
from itertools import product,combinations
from functools import lru_cache
from math import comb,isqrt
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def split(k,N):
    for x in range(min(k,N[0])+1):
        for y in range(min(k-x,N[1])+1):
            z=k-x-y
            if z<=N[2]: yield (x,y,z)

# Pin one cylinder. The 3 coordinate blocks are its positive, negative
# and free positions. Variables count other cylinders by six incidences.
# Keep the pivot explicitly fixed at multiplicity 1 for layer and star cuts.
def orbitLP(q,n,pivot):
    G=(7-pivot,pivot,n-7)
    K=list(product(*(range(g+1) for g in G)))
    types=[]
    for r,qr in enumerate(q):
        if not qr: continue
        for B in split(r,G):
            for A in split(7-r,tuple(g-b for g,b in zip(G,B))):
                pinned=(B==(0,pivot,0) and A==(7-pivot,0,0))
                if pinned or A[1]+B[0]:
                    types.append((r,A,B,pinned))
    V=len(types)
    eq=np.array([[int(t[0]==r) for t in types] for r in range(3)])
    # Normalize by layer size, hence all entries are probabilities.
    def layer(t,k):
        _,A,B,_=t
        return np.prod([C(g-a-b,i-b) for g,a,b,i in zip(G,A,B,k)])
    rows=[]; rhs=[]
    for k in K:
        col=[int(layer(t,k)) for t in types]
        if any(col):
            rows.append(col)
            rhs.append(int(np.prod([C(g,i) for g,i in zip(G,k)])))
    def cut(v,b):
        if any(v):
            rows.append(v); rhs.append(b)
    for B in {t[2] for t in types}:
        cut([int(t[2]==B) for t in types],int(np.prod([C(g,b) for g,b in zip(G,B)])))
    for subset in range(1,8):
        U=[i for i in range(3) if subset>>i&1]
        for g in range(3):
            if not G[g]: continue
            # At each vertex in g, take the negative star restricted to
            # singleton rows and rows whose OTHER minus endpoint lies in U.
            # All unordered pairs are charged to a plus literal in U of
            # one of those rows, at most once per literal per star center.
            mult=[B[g] if all(B[h]-(g==h)<=0 for h in range(3) if h not in U)
                  else 0 for r,A,B,pin in types]
            cost=[c*sum(A[h] for h in U) for c,(r,A,B,pin) in zip(mult,types)]
            for j in range(1,14):
                cut([j*c-z for c,z in zip(mult,cost)],G[g]*C(j+1,2))
    bounds=[(1,1) if pin else (0,None) for r,A,B,pin in types]
    X=np.array(rows); b=np.array(rhs)
    scale=np.maximum(1,b)
    # A common nonnegative violation makes a dual available even when
    # feasibility fails. Check exact weak duality, including row bounds.
    res=linprog([0]*V+[1],A_ub=np.column_stack([X/scale[:,None],-np.ones(len(b))]),
                b_ub=b/scale,A_eq=np.column_stack([eq,np.zeros(3)]),b_eq=q,
                bounds=bounds+[(0,None)],method="highs")
    if not res.success: return res.message
    if res.fun<1e-8: return "open"
    # Exact certificate using optimal floating multipliers as hints:
    # eliminate exact type totals via minimizing each reduced cost over
    # its row class, after fixing the pivot. No rational reconstruction
    # of nonbasic zero slacks is required.
    D=10**14
    y=[max(0,round(-D*x/s)) for x,s in zip(res.ineqlin.marginals,scale)]
    costs=np.array(y,dtype=object)@X
    lower=next(c for c,t in zip(costs,types) if t[3])
    for r,qr in enumerate(q):
        if qr>(r==pivot):
            lower+=(qr-(r==pivot))*min(c for c,t in zip(costs,types) if t[0]==r and not t[3])
    gap=lower-sum(v*int(a) for v,a in zip(y,b))
    return "exact" if gap>0 else "inexact"

live={(0,0):range(20,30),(0,1):range(20,29),(0,2):range(21,29),
      (0,3):range(21,29),(0,4):range(23,28),(0,5):range(24,27),
      (1,0):range(22,28),(1,1):range(23,26)}
for (a,b),ns in live.items():
    q=(a,b,53-3*a-2*b)
    for n in ns:
        results=[]
        for r in range(3):
            if q[r]:
                status=orbitLP(q,n,r)
                results.append((r,status))
                if status=="exact": break
        print(q,n,results,flush=True)
```
