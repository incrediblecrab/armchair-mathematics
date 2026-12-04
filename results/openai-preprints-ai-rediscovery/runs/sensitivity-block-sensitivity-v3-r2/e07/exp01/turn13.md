```python
from fractions import Fraction as F
from itertools import product
from time import monotonic
from math import gcd
from functools import reduce
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Look for short proofs using means of labels alone. After turning each
# nonminimal matching pair into a singleton, an orbit is (i,a,b):
# i selected singleton rows, a half-full pairs, b full pairs.
# No invariance is imposed on the Boolean labeling.
rs=list(map(F,("1/3","1/2","2/3","1","3/2","2","3")))
end=monotonic()+255

def trial(h,r,R):
    p=7-h
    vs=[(i,a,b) for i in range(h+1) for a in range(p+1)
        for b in range(p-a+1) if i+a+2*b<=R]
    ids={v:j for j,v in enumerate(vs)}
    known={(0,0,0):0,(0,1,0):0,(0,0,1):1}
    if h: known[1,0,0]=1
    free=[v for v in vs if v not in known]
    idx={v:j for j,v in enumerate(free)}
    rows={}
    def row(coeff,rhs,name):
        coeff=dict(coeff)
        for v,c in list(coeff.items()):
            if v in known:
                rhs-=known[v]*c
                del coeff[v]
            elif c==0: del coeff[v]
        div=reduce(gcd,(abs(c) for c in coeff.values()),abs(rhs)) or 1
        key=tuple(sorted((idx[v],c//div) for v,c in coeff.items()))
        rhs//=div
        if key and sum(max(0,c) for j,c in key)<=rhs:return
        if not key and rhs>=0:return
        if key not in rows or rows[key][0]>rhs:rows[key]=(rhs,name)
    for v in free:
        row({v:1},1,("box+",v));row({v:-1},0,("box-",v))
    for v in vs:
        i,a,b=v
        adj=[((i+1,a,b),h-i,1),((i-1,a,b),i,-1),
             ((i,a+1,b),2*(p-a-b),1),((i,a-1,b),a,-1),
             ((i,a-1,b+1),a,1),((i,a+1,b-1),2*b,-1)]
        adj=[(u,m,d) for u,m,d in adj if m and u in ids]
        for lab in (0,1):
            if known.get(v,lab)!=lab:continue
            P,Q=r.numerator,r.denominator
            weights=[Q if d==1 else P for u,m,d in adj]
            cap=3*(P if lab else Q)
            patterns=np.array([ks for ks in product(*(range(min(m,cap//w)+1)
                       for (_,m,_),w in zip(adj,weights))) if sum(x*y for x,y in zip(ks,weights))<=cap],
                       dtype=int)
            for lam in product(range(3),repeat=len(adj)):
                if reduce(gcd,lam,0)!=1:continue
                M=int((patterns@lam).max())
                W=sum(l*m for l,(_,m,_) in zip(lam,adj))
                if M==W:continue
                # E[#opposite neighbors * lambda | center label]
                # is <=M. Difference of endpoint means lower-bounds
                # oriented crossing probability, including negative values.
                s=-1 if lab else 1
                c={u:s*l*m for l,(u,m,d) in zip(lam,adj)}
                c[v]=s*(M-W)
                row(c,0 if lab else M,(v,lab,lam))
    names=[];rr=[];cc=[];dd=[];bb=[]
    for key,(rhs,name) in rows.items():
        j=len(bb);bb.append(rhs);names.append(name)
        for k,c in key:rr.append(k);cc.append(j);dd.append(c)
    A=coo_matrix((dd,(rr,cc)),shape=(len(free),len(bb))).tocsr()
    # Sparse Farkas certificate: a nonnegative combination with zero
    # coefficient at every free orbit and strictly negative RHS.
    sol=linprog(np.ones(len(bb)),A_eq=A,b_eq=np.zeros(len(free)),
        A_ub=np.array(bb,dtype=float)[None,:],b_ub=[-1.],bounds=(0,None),method="highs")
    if not sol.success:return None
    y=[F(float(z)).limit_denominator(10**7) if z>1e-10 else F(0) for z in sol.x]
    # Even if the recovered coefficients are not an exact null vector,
    # check separation over the entire unit box in rational arithmetic.
    residual=[F(0)]*len(free)
    rhs=F(0); support=[]
    for ((key,(b,name)),z) in zip(rows.items(),y):
        if not z:continue
        support.append((name,str(z)))
        rhs+=b*z
        for j,c in key:residual[j]+=c*z
    gap=sum(min(z,0) for z in residual)-rhs
    assert gap>0
    return support,gap

pending={(h,r) for h in range(4) for r in rs}
best=None
for R in (3,4,5,6,8):
    for h in range(4):
        row=[]
        for r in rs:
            if (h,r) not in pending: row.append(".");continue
            if monotonic()>end:row.append("?");continue
            ans=trial(h,r,R)
            if ans is None:row.append("-");continue
            support,gap=ans
            pending.remove((h,r));row.append(str(len(support)))
            if best is None or len(support)<len(best[3]):best=(h,str(r),R,support,str(gap))
        print("radius",R,"h",h,"supports by ratio",*row,flush=True)
    if monotonic()>end or not pending:break
print("unresolved by first-moment inequalities:",sorted((h,str(r)) for h,r in pending))
print("shortest certificate:",best)
```
