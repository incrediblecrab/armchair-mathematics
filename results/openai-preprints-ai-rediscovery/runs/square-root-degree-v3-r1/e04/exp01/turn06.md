```python
import itertools, math
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

@lru_cache(None)
def C(n,k):
    return math.comb(n,k) if 0<=k<=n else 0

def profiles(n):
    for a,b,i,j,q in itertools.product(range(2),range(2),range(n+1),range(n+1),range(17)):
        u,v=(1-2*a)*i,(2*b-1)*j
        B=b-a-u
        V=v-u-2*B
        z=q-16*a-8*u-4*B+2*V
        y=V-2*z
        h=(a,u,B-y-z,y,z)
        ls=tuple(sum(h[t]*C(n-t,k-t) for t in range(5)) for k in range(n+1))
        if all(0<=v<=C(n,k) for k,v in enumerate(ls)):
            yield h,ls

@lru_cache(None)
def samples(h):
    c=list(h); c[1]-=1
    if not any(c):
        return tuple(np.linspace(0.001,0.5,121))
    while c and not c[-1]: c.pop()
    while len(c)>1 and not c[0]: c.pop(0)
    while len(c)>1 and sum(c)==0: c=list(itertools.accumulate(c))[:-1]
    return tuple(sorted({round(z.real,13) for z in np.polynomial.polynomial.polyroots(c)
                         if abs(z.imag)<1e-7 and 0<z.real<=0.5000000001}))

def setup(n,j):
    terms=[(a,b) for a in range(min(j,4)+1) for b in range(min(n-j,4-a)+1)]
    cells=list(itertools.product(range(j+1),range(n-j+1)))
    size=np.array([C(j,u)*C(n-j,v) for u,v in cells])
    R=np.array([[C(j-a,u-a)*C(n-j-b,v-b) for a,b in terms] for u,v in cells])
    H=np.array([[int(a+b==k) for a,b in terms] for k in range(5)])
    # Greedy signed bit moment grouped by total Hamming weight.
    lookup=[]
    for k in range(n+1):
        lookup.append(np.r_[0,np.cumsum([2*u-k for u in range(min(j,k),max(0,k-n+j)-1,-1)
                                         for _ in range(C(j,u)*C(n-j,k-u))])])
    ab=np.array(terms)
    def objective(p):
        return (ab[:,0]-ab[:,1])*p**np.maximum(ab.sum(1)-1,0)
    return R,H,size,lookup,objective,terms

for n in (8,9,10,11,12,13,14):
    stats=Counter(); hits=[]; best=(-math.inf,None)
    systems=[setup(n,j) for j in range(n+1)]
    pool=[]
    for h,ls in profiles(n):
        ps=np.asarray(samples(h))
        if not len(ps): continue
        K=np.arange(n+1)
        # Exact ordering in each layer, floating point evaluation at the roots.
        bf=ps[:,None]**K*(1-ps[:,None])**(n-K)/(ps*(1-ps))[:,None]
        for j,(R,H,size,lookup,obj,terms) in enumerate(systems):
            moments=np.array([arr[v] for arr,v in zip(lookup,ls)])
            fast=bf@moments-(2*j-n)*ps*(bf@ls)
            for t in np.flatnonzero(fast>2-1e-8):
                pool.append((h,j,float(ps[t]),float(fast[t])))
    stats['greedy candidates']=len(pool)
    # Probe higher arities by descending greedy bound if the pool becomes large.
    if len(pool)>6500:
        pool=sorted(pool,key=lambda z:-z[3])[:4500]+pool[::max(2,len(pool)//1800)]
    for h,j,p,ub in pool:
        R,H,size,lookup,obj,terms=systems[j]
        v=obj(p)
        res=linprog(-v,A_ub=np.vstack((R,-R)),b_ub=np.r_[size,size*0],
                    A_eq=H,b_eq=h,bounds=(None,None),method='highs')
        if res.status==2:
            stats['infeasible profile']+=1
            continue
        assert res.success,res.message
        val=-res.fun
        if val>best[0]: best=val,(h,j,p,ub)
        if val>2+1e-8:
            stats['LP strict hits']+=1
            hits.append((val,h,j,p,ub))
    if hits:
        hits.sort(reverse=True)
        imax=(-math.inf,None)
        for val,h,j,p,ub in hits[:20]:
            R,H,size,lookup,obj,terms=systems[j]
            A=np.vstack((R,H))
            res=milp(-obj(p),integrality=np.ones(len(terms)),
                     bounds=Bounds(-np.inf,np.inf),
                     constraints=LinearConstraint(A,np.r_[size*0,h],np.r_[size,h]),
                     options={'time_limit':1.})
            if res.x is not None and -res.fun>imax[0]:
                imax=-res.fun,(h,j,p,list(zip(terms,np.rint(res.x).astype(int).tolist())))
        print("best integer profile among first 20 LP hits:",imax,flush=True)
    print("n",n,stats,"LP solves",len(pool),"best",best,flush=True)
    if n>=10 and len(pool)>4000: break
```
