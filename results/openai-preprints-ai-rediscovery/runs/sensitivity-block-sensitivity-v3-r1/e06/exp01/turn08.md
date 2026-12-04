```python
from itertools import product
from scipy.optimize import linprog
from fractions import Fraction
import numpy as np

def small(p,fluxes):
    J=[i for i in range(1,6) if p[i-1]]
    cols=[];eq={};ub={}
    def col(tag,E,H):
        n=len(cols);cols.append(tag)
        for rows,terms in ((eq,E),(ub,H)):
            for key,coef in terms:
                rows.setdefault(key,{})[n]=coef
    rhs={}
    for k in J:
        if k==1: continue
        rhs['donor',k]=k*p[k-1]
        # Counts of all losses on multi shifts, without a cap on multiplicity.
        col(('M',k),[(('donor',k),1)],[(('twice',k),2)]+
            ([(('guard',k),1)] if p[0]==5 and k==2 else []))
        for j in J:
            if j==5 or (k==j and p[j-1]==1): continue
            e=(('charge',k,j),1)
            col(('L',k,j),[e],[(('twice',k),-1)]+
                ([(('guard',k),-1)] if p[0]==5 and k==2 and j==1 else []))
            if j<k:
                terms=[e,(('donor',k),1)]
                if j==k-1 and k in fluxes:
                    terms += [(('from',k),-1),(('to',k),-1)]
                col(('U',k,j),terms,[])
    for j in J:
        rhs['ends',j]=p[j-1]
        for c0 in product(*(range(1+min(5-j,g*(p[g-1]-(g==j)))) for g in J if g>=2)):
            if sum(c0)>5-j:continue
            c=dict(zip([g for g in J if g>=2],c0))
            # Ignore singleton-singleton endpoint edges: only the counts of
            # exterior edges in the participating donor classes are retained.
            for u in range(1+(j if j in fluxes and j-1 in J else 0)):
                for v in range(1+(c.get(j+1,0) if j+1 in fluxes else 0)):
                    terms=[(('ends',j),1)]; H=[]
                    for g,x in c.items():
                        if x:
                            if j==1: terms.append((('charge',g,j),-x))
                            else: H.append((('slack',g,j),-x))
                    if u:
                        terms += [(('from',j),u)]
                    if v:
                        terms += [(('to',j+1),v)]
                    for k,n in ((j,u),(j+1,-v)):
                        if n:
                            other=sum(x for g,x in c.items() if g not in (k,k-1))
                            terms.append((('flux',k,other),n))
                    col(('state',j,c0,u,v),terms,H)
    for k in J:
        for j in J:
            if j!=1 and ('charge',k,j) in eq:
                row=eq.pop(('charge',k,j))
                ub.setdefault(('slack',k,j),{}).update(row)
    def mat(rows):
        keys=list(rows); A=np.zeros((len(keys),len(cols)))
        for i,k in enumerate(keys):
            for v,n in rows[k].items(): A[i,v]=n
        return A,np.array([rhs.get(k,0) for k in keys]),keys
    A,b,ek=mat(eq);G,h,gk=mat(ub)
    # Minimum l1 Farkas proof; check dual certificate over rationals.
    M=np.vstack([A,-A,G]);r=np.concatenate([b,-b,h])
    res=linprog(np.ones(len(r)),A_ub=-M.T,b_ub=np.zeros(len(cols)),
                A_eq=r.reshape(1,-1),b_eq=[-1],method='highs')
    if not res.success: return None
    ys=[Fraction(float(x)).limit_denominator(100000) for x in res.x]
    assert sum(y*int(v) for y,v in zip(ys,r))==-1
    assert all(sum(ys[i]*int(M[i,t]) for i in np.flatnonzero(M[:,t]))>=0 for t in range(M.shape[1]))
    return [(k,y) for k,y in zip(ek+gk,[u-v for u,v in zip(ys,ys[len(ek):])]+ys[2*len(ek):]) if y]

for p in [(3,12,11,0,0),(4,10,12,0,0),(5,8,13,0,0),(5,9,11,1,0),
          (5,10,9,2,0),(5,10,10,0,1)]:
    for F in [[2],[3],[2,3],[2,3,4,5]]:
        cert=small(p,F)
        if cert:
            print(p,F,cert,flush=True);break
    else:print(p,'feasible relaxation',flush=True)
```
