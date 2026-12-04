```python
from math import comb
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def km(n):
    return np.array([[sum((-1)**h*comb(r,h)*comb(n-r,k-h)
                          for h in range(max(0,k+r-n),min(k,r)+1))
                      for r in range(n+1)] for k in range(n+1)],dtype=np.int64)

def anchored(m,h):
    # Mark an indexed zero 8-set U having h positions in A.
    ns=(h,m-h,8-h,16-m+h)
    d,e=m//2%2,h//2%2
    W=list(product(*(range(n+1) for n in ns),range(2)))
    R=[v for v in W if any(v) and not (sum(v[:4])+d*v[4])%2
       and not (v[0]+v[2]+e*v[4])%2]
    Rn=np.array(R).T
    P=[]
    for v in W:
        a,b,c,f,z=v
        if not (v==(0,0,0,0,1) or
                (sum(v[:4]) in (4,12,20) and not (a+b)%2 and z==(a+b)//2%2)):
            continue
        def flip(v,mask):
            return tuple(n-x if j in mask else x for j,(n,x) in enumerate(zip(ns,v))) + (
                v[4] ^ (e if mask==(0,2) else d if len(mask)==4 else d^e),)
        if all(v<=flip(v,mask) for mask in ((0,2),(1,3),(0,1,2,3))):
            P.append(v)
        # A translate need not itself have a forbidden weight; select the
        # minimum among *forbidden* profiles in the orbit, not all profiles.
    def forbidden(v):
        a,b,c,f,z=v
        return v==(0,0,0,0,1) or (a+b+c+f in (4,12,20)
               and (a+b)%2==0 and z==(a+b)//2%2)
    P=[]
    for v in filter(forbidden,W):
        orb=[v,flip(v,(0,2)),flip(v,(1,3)),flip(v,(0,1,2,3))]
        if v==min(w for w in orb if forbidden(w)): P.append(v)
    V=np.array(P).T
    den=np.ones(len(P),dtype=np.int64)
    cap=np.ones(len(R),dtype=np.int64)
    H=1-2*(V[4,:,None]*Rn[4])
    for n,v,r in zip(ns,V,Rn):
        bn=np.array([comb(n,i) for i in range(n+1)],dtype=np.int64)
        H*=km(n)[v[:,None],r]
        den*=bn[v]
        cap*=bn[r]
    cap=np.minimum(cap,256)
    res=linprog(np.ones(len(R)),A_eq=H/den[:,None],b_eq=-np.ones(len(P)),
                bounds=np.column_stack((0*cap,cap)),method="highs-ds")
    if not res.success: return res.message
    scale=10**14
    y=[round(scale*float(t)/int(z)) for t,z in zip(res.eqlin.marginals,den)]
    nz=[i for i,v in enumerate(y) if v]
    lb=scale-sum(y[i]*int(den[i]) for i in nz)
    for k,c in enumerate(cap):
        slack=scale-sum(y[i]*int(H[i,k]) for i in nz)
        lb+=int(c)*min(0,slack)
    return -(-lb//scale)

for m in (6,8,10,12):
    result={h:anchored(m,h) for h in range(0,min(8,m)+1,2)
            if m!=12 or h<=4}
    if m==12: result.update({6:result[2],8:result[0]})
    surviving=[h for h,v in result.items() if not isinstance(v,int) or v<=512]
    # Every miss partitions into three zero 8-sets: apply Lemma 2.1
    # twice to 15 terms, then take the remaining 8 terms by complement.
    partitions=[(a,b,c) for a,b,c in product(surviving,repeat=3)
                if a<=b<=c and a+b+c==m]
    print(m,"anchored exact lower bounds",result,"surviving partitions",partitions,flush=True)
```
