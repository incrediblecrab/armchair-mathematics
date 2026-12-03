```python
# Add the planes n*(lambda_i+lambda_j)=integer to the localization.
# Along an edge fiber the cut heights have slopes (0,0),(-1,-1),
# (-1,0),(0,-1); along a midpoint fiber they have slopes 0,+/-e1,+/-e2.
# Thus both offset arrangements refine to unit squares split by both diagonals.
import time, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def solve(n):
    start=time.monotonic()
    keys={}
    E,U={},{}
    def cell(vals,D):
        a,b,c,d=sorted(vals)
        key=(a//D,b//D,c//D,d//D,(a+b)//D,(a+c)//D,(a+d)//D)
        if key not in keys: keys[key]=len(keys)
        return keys[key]
    def forms(kind):
        # (constant, coefficient of x, coefficient of y), defining cut height.
        if kind=='e':
            return ([(k,0,0) for k in range(n+1)]+[(n-k,-1,-1) for k in range(n+1)]
                    +[(k,-1,0) for k in range(1,n)]+[(k,0,-1) for k in range(1,n)])
        return ([(2*k,s,0) for k in range(n+1) for s in (-1,1)]
                +[(n-2*k,0,s) for k in range(n+1) for s in (-1,1)]
                +[(k,0,0) for k in range(1,n)])
    def ev(f,x,y,D): return D*f[0]+x*f[1]+y*f[2]
    for kind in ['e','m']:
        fs=forms(kind)
        for i in range(n):
            for j in range(i+1):
                if i+j>=n: continue
                corners=[(2*i,2*j),(2*i+2,2*j),(2*i+2,2*j+2),(2*i,2*j+2)]
                for k in range(4):
                    tri=[corners[k-1],corners[k],(2*i+1,2*j+1)]
                    X=sum(v[0] for v in tri); Y=sum(v[1] for v in tri)
                    if X<Y or X+Y>=6*n: continue
                    lo,hi=(0,6*n-X-Y) if kind=='e' else (X,6*n-Y)
                    cuts=sorted((ev(f,X,Y,6),f) for f in fs if lo<=ev(f,X,Y,6)<=hi)
                    assert cuts[0][0]==lo and cuts[-1][0]==hi
                    rows=[Counter() for v in tri]
                    for (u,f),(v,g) in zip(cuts,cuts[1:]):
                        if v==u: continue
                        w=u+v
                        idx=(cell([w,12*n-2*X-2*Y-w,2*X,2*Y],12) if kind=='e'
                             else cell([w+2*X,w-2*X,12*n-w+2*Y,12*n-w-2*Y],24))
                        for row,(x,y) in zip(rows,tri):
                            dv=ev(g,x,y,2)-ev(f,x,y,2)
                            assert dv>=0
                            if dv: row[idx]+=dv
                    forced=kind=='e' and X+Y<3*n
                    for row in rows:
                        if not row: continue
                        if kind=='m': row[-1]=-2*n
                        t=tuple(sorted(row.items()))
                        if forced: E[t]=2*n
                        else: U[t]=2*n if kind=='e' else 0
    N=len(keys)
    def mat(R):
        ii,jj,vv=[],[],[]
        for i,r in enumerate(R):
            for j,v in r: ii.append(i); jj.append(j if j>=0 else N); vv.append(v)
        return coo_matrix((vv,(ii,jj)),shape=(len(R),N+1)).tocsr()
    res=linprog([0]*N+[1],A_ub=mat(U),b_ub=list(U.values()),
                A_eq=mat(E),b_eq=list(E.values()),bounds=(0,None),method='highs',
                options={'time_limit':30})
    print('n',n,'orbits',N,'eq',len(E),'ub',len(U),'status',res.status,
          'cap',res.fun,'time',round(time.monotonic()-start,1),flush=True)
    if res.success and res.fun<math.sqrt(2)-1e-8:
        # Ask for an exact rationally verifiable feasible point by imposing
        # a rational cap and using a basic solution.
        from fractions import Fraction as F
        cap=F(math.floor(math.sqrt(2)*10000),10000)
        res=linprog([0]*(N+1),A_ub=mat(U),b_ub=list(U.values()),A_eq=mat(E),
                    b_eq=list(E.values()),bounds=[(0,None)]*N+[(0,float(cap))],method='highs')
        assert res.success
        vals=[F(float(z)).limit_denominator(10**7) for z in res.x]
        def dot(t): return sum(c*vals[j] for j,c in t)
        ok=(min(vals)>=0 and vals[-1]<=cap and all(dot(t)==b for t,b in E.items())
            and all(dot(t)<=b for t,b in U.items()))
        print('exact',ok,'rational cap',cap,flush=True)
        if ok:
            print('nonzero orbit weights:',[(k,str(vals[j])) for k,j in keys.items() if vals[j]])
            return True

for n in [2,4,6,8,10,12,16,20,24,28,32]:
    if solve(n): break
```
