```python
from pathlib import Path
src = r'''
import pickle
from math import comb
from itertools import accumulate
from collections import Counter
import numpy as np

def quotient(B,n,k):
    p=[0]*(1+max(k*i+j for i,j,b in B))
    for i,j,b in B:
        p[k*i+j]+=b
    for _ in range(n):
        p=list(accumulate(p))
        assert p and p.pop()==0, ("nonzero remainder",n,k)
    while p and not p[-1]:
        p.pop()
    return p

def run():
    with open("chamber_B10.pkl","rb") as f:
        data=pickle.load(f)
    stats=Counter()
    bad=[]
    neg=[]
    ex=((4,3,2,1),(3,2,2,2,1))
    bysize=Counter()

    def tally(C,kind,key,L):
        # C has Newton multi-index on its first axis.
        pos=np.count_nonzero(C>0)
        minus=np.count_nonzero(C<0)
        stats[kind+"_Newton_positive"]+=pos
        stats[kind+"_Newton_negative"]+=minus
        stats[kind+"_Newton_zero"]+=C.size-pos-minus
        zero=np.all(C==0,axis=0)
        fail=np.any(C<0,axis=0)
        stats[kind+"_chambers"]+=zero.size
        stats[kind+"_identically_zero"]+=np.count_nonzero(zero)
        stats[kind+"_negative_difference_chambers"]+=np.count_nonzero(fail)
        stats[kind+"_positive_at_origin"]+=np.count_nonzero((C[0]>0)&~fail)
        for loc in np.argwhere(fail):
            idx=tuple(map(int,loc))
            bad.append((key,kind,L,idx,tuple(C[(slice(None),)+idx])))

    for ix,(key,B) in enumerate(data.items(),1):
        lam,mu=key
        n=sum(lam); L=max(j for i,j,b in B); H=max(i for i,j,b in B)
        bysize[n]+=1
        stats["max_L"]=max(stats["max_L"],L)
        stats["max_H"]=max(stats["max_H"],H)
        for k in range(1,L+1):
            p=quotient(B,n,k)
            stats["small_k_polys"]+=1
            stats["small_k_positive"]+=sum(x>0 for x in p)
            stats["small_k_zero_inside_0_to_degree"]+=p.count(0)
            for d,x in enumerate(p):
                if x<0: neg.append((key,k,d,x))
        # One exact quotient supplies every required sample at this k.
        # F[w,h,r]: k=L+1+w, d=hk+r, fixed r<L.
        # G[u,v,h]: k=L+1+u+v, d=hk+L+u.
        F=np.empty((n,H+1,L),dtype=object)
        G=np.zeros((n,n,H+1),dtype=object)
        for w in range(n):
            k=L+1+w
            p=quotient(B,n,k)
            if any(x<0 for x in p):
                neg.extend((key,k,d,x) for d,x in enumerate(p) if x<0)
            assert len(p)<=(H+1)*k
            M=np.array(p+[0]*((H+1)*k-len(p)),dtype=object).reshape(H+1,k)
            F[w]=M[:,:L]
            for u in range(w+1):
                G[u,w-u]=M[:,L+u]

        fixed=[]
        for a in range(n):
            fixed.append(F[0].copy())
            F=F[1:]-F[:-1]
        fixed=np.stack(fixed)
        tally(fixed,"fixed",key,L)

        mixed=[]; orders=[]
        for a in range(n):
            row=G[0]
            for b in range(n-a):
                orders.append((a,b))
                mixed.append(row[0].copy())
                row=row[1:]-row[:-1]
            G=G[1:]-G[:-1]
        mixed=np.stack(mixed)
        tally(mixed,"mixed",key,L)
        # h=H, r>=L is fully activated. Its affine parameterization
        # of (k,d) is invertible, so the zero polynomial also covers h>H.
        assert not np.any(mixed[:,H]), ("tail",key)
        stats["zero_tail_identities"]+=1

        if key==ex:
            h=5; K=1009; w=K-L-1
            print("example",key,"L,H",L,H)
            for label,coeff,d in (
                ("r=0",list(fixed[:,h,0]),h*K),
                ("r=k-1",[mixed[i,h] for i,(a,b) in enumerate(orders) if b==0],(h+1)*K-1)):
                val=sum(x*comb(w,a) for a,x in enumerate(coeff))
                direct=sum(z*comb(n-1+d-K*i-j,n-1) for i,j,z in B if K*i+j<=d)
                assert val==direct
                print(label,"Newton",coeff,"k,d,value",K,d,val)
        if ix%400==0:
            print("processed",ix,"bad chambers",len(bad),"negative values",len(neg),flush=True)

    print("pairs by size",sorted(bysize.items()))
    print("statistics",sorted(stats.items()))
    print("actual negatives",len(neg),neg[:3])
    print("failed Newton chambers",len(bad),bad[:2])
    if bad or neg:
        with open("chamber_unresolved.pkl","wb") as f:
            pickle.dump((bad,neg),f)

if __name__=="__main__":
    run()
'''
Path("chamber_check.py").write_text(src)
exec(compile(src,"chamber_check.py","exec"))
```
