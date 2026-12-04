```python
import itertools as it
import math
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

B = math.comb
@lru_cache(None)
def kr(n,i,k):
    return sum((-1)**s * B(i,s)*B(n-i,k-s) for s in range(max(0,k-n+i),min(i,k)+1))

def pilot(n,d):
    lev = range(1,d+1,2)
    labs = [(a,b,t) for a in lev for b in lev if a<=b for t in range(a+1) if a+b-t<=n]
    @lru_cache(None)
    def H(i,j,h,a,b,r):
        z=0
        for e in it.combinations_with_replacement(range(4),r):
            c=[e.count(q) for q in range(4)]
            ns=[n-i-j+h,i-h,j-h,h]
            if any(k>v for k,v in zip(c,ns)): continue
            z+=(-1)**(c[1]+c[2])*math.prod(B(v,k) for k,v in zip(c,ns))*kr(n-r,i-c[1]-c[3],a-r)*kr(n-r,j-c[2]-c[3],b-r)
        return z
    def orb(i,j,h,a,b,t):
        return sum((-1)**(r-t)*B(r,t)*H(i,j,h,a,b,r) for r in range(t,min(a,b)+1))
    tab=np.zeros((n+1,n+1,n+1,len(labs)),dtype=np.int64)
    for i in range(n+1):
        for j in range(i,n+1):
            for h in range(max(0,i+j-n),i+1):
                tab[i,j,h]=tab[j,i,h]=[orb(i,j,h,a,b,t)+(orb(j,i,h,a,b,t) if a!=b else 0) for a,b,t in labs]
    I=np.arange(n//2+1)
    D=tab[I,I,I]
    obj=np.array([v if a==b==1 else 0 for (a,b,t),v in zip(labs,D[0])])
    def comp(k,m):
        if k==1:
            yield (m,)
        else:
            for a in range(m+1):
                for rest in comp(k-1,m-a): yield (a,)+rest
    cells=np.array(list(comp(8,n)),dtype=np.int16)
    i,j,k=[cells[:,[t for t in range(8) if t&b]].sum(1) for b in [1,2,4]]
    ij,jk,ik=[cells[:,[t for t in range(8) if t&b==b]].sum(1) for b in [3,6,5]]
    keep=(i<=j)&(j<=k)&(i+k<=n)
    i,j,k,ij,jk,ik=[v[keep] for v in [i,j,k,ij,jk,ik]]
    A,ix=np.unique(tab[i,j,ij]+tab[i,k,ik]+tab[j,k,jk],axis=0,return_index=True)
    Ad=A/D[0]
    active=set()
    for iteration in range(350):
        idx=sorted(active)
        r=linprog(-obj/D[0],A_ub=-Ad[idx] if idx else None,b_ub=np.ones(len(idx)) if idx else None,
                  A_eq=D/D[0],b_eq=np.ones(len(I)),bounds=(-100,100),method='highs')
        assert r.success,r.message
        viol=Ad@r.x+1
        if viol.min()>=-1e-8: break
        for q in np.argsort(viol)[:min(15,len(A))]:
            if viol[q]<-1e-8: active.add(int(q))
    else: raise ValueError('iteration limit')
    ws=[F(float(-x)).limit_denominator(10**8) for x in r.ineqlin.marginals]
    vs=[F(float(-x)).limit_denominator(10**8) for x in r.eqlin.marginals]
    cert=(np.array(vs,dtype=object)@D-np.array(ws,dtype=object)@A[idx]).tolist()==obj.tolist()
    p=[F(float(x/q)).limit_denominator(10**9) for x,q in zip(r.x,D[0])]
    l=math.lcm(*(x.denominator for x in p))
    v=np.array([int(x*l) for x in p],dtype=object)
    feas=(D.astype(object)@v==l).all() and (A.astype(object)@v>=-l).all()
    bound=sum(ws)+sum(vs)
    print("n,d",n,d,"rows",len(A),"dual",str(bound) if cert else str(-r.fun),"exact dual/primal",cert and min(ws)>=0,feas,"target",d,flush=True)
    if n==9 and d==3:
        for e,w in zip(idx,ws):
            if w:
                h=ix[e]
                print("tri",tuple(int(x[h]) for x in [i,j,k,ij,jk,ik]),w,A[e].tolist())
        print("D",D.tolist(),"v",vs)
    if d==3 and bound>3 and feas:
        print("rational primal",p,"objective",sum(x*int(y) for x,y in zip(p,obj)))
for n in [9,10,11,12,15]:
    pilot(n,3)
for n in [9,11,13,15]:
    pilot(n,5)
```
