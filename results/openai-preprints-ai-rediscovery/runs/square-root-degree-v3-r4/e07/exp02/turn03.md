```python
from math import comb
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import time

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def screen(n):
    start=time.monotonic()
    k=np.arange(n+1)
    def col(m,a):
        return np.array([C(m,int(j)-a) for j in k],dtype=np.int64)
    cap=col(n,0)
    cap0=col(n-1,0)
    cap1=col(n-1,1)
    F=[col(n-8,i) for i in range(9)]
    D=np.array([F[i]-F[8-i] for i in range(4)])
    base=sum(C(7,j)*col(n-7,j) for j in range(4,8))
    # For q[k] = #minus on shell k with a specified coordinate equal to +,
    # q*(z)=r(z)/(1+z) is the dummy-coordinate row. A flip avoiding the
    # marked coordinate does not change q-q*. For a flip containing it,
    # q-q* changes by +/- one of the following four integer columns.
    B=np.array([col(n-9,j)+col(n-9,9-j) for j in range(1,5)])
    def divide(r):
        q=r.copy()
        for j in range(1,n+1): q[j]-=q[j-1]
        assert q[-1]==0
        return q
    def coeff(v):
        h=[]
        for j in range(4):
            h.append(int(v[j+1]))
            v=v-h[-1]*B[j]
        assert not v.any()
        return np.array(h)
    # Check that every reflected seven-majority (in particular the unreflected
    # seed) and the dictator give integral row coordinates at the start.
    for j in range(8):
        r=sum(C(7-j,a)*C(j,b)*col(n-7,a+b)
              for a in range(8-j) for b in range(j+1) if a+j-b>=4)
        q=divide(r)
        for side in (+1,-1):
            t=j-(side==-1)
            if not 0<=t<=6: continue
            row=sum(C(6-t,a)*C(t,b)*col(n-7,a+b)
                    for a in range(7-t) for b in range(t+1)
                    if a+t-b+(side==-1)>=4)
            coeff(row-q)
    coeff(-divide(col(n-1,1)))
    # Check that the dictator shell differs integrally from majority's.
    v=col(n-1,1)-base
    for j in range(4): v=v-v[j]*D[j]
    assert not v.any()

    def profiles():
        for h in range(2):
            r=base+h*D[0]
            for a in range(-r[1],cap[1]-r[1]+1):
                u=r+a*D[1]
                for b in range(-u[2],cap[2]-u[2]+1):
                    v=u+b*D[2]
                    K0=140-8*h-6*a-4*b
                    for K in (170,172,174,176):
                        z=(K0-K)//2
                        p=v+z*D[3]
                        if np.all((0<=p)&(p<=cap)):
                            yield K,p
    # All integral rows in a type's intervals, retaining only both endpoints
    # in the last coefficient, sufficient for every linear separator.
    def rows(q,l,u):
        if np.any(l>u) or not l[0]<=q[0]<=u[0]: return None
        a=np.arange(l[1]-q[1],u[1]-q[1]+1)
        if not len(a): return None
        ab=[]
        for x in a:
            y=q[2]+x*B[0,2]
            bs=np.arange(l[2]-y,u[2]-y+1)
            if len(bs): ab.append(np.column_stack((np.full(len(bs),x),bs)))
        if not ab: return None
        ab=np.concatenate(ab)
        shift=q[3]+ab@B[:2,3]
        count=int(u[3]-l[3]+1)
        if count<=0: return None
        pre=np.column_stack((np.repeat(ab,count,axis=0),
              (np.arange(count)[None,:]+l[3]-shift[:,None]).ravel()))
        lo=np.full(len(pre),-10**8,dtype=np.int64)
        hi=-lo
        # The bounds for k and n-k coincide after imposing antipodality,
        # but use all nonzero columns explicitly.
        for j in range(4,n):
            v=q[j]+pre@B[:3,j]
            d=int(B[3,j])
            if d:
                lo=np.maximum(lo,-((v-l[j])//d))
                hi=np.minimum(hi,(u[j]-v)//d)
            else:
                hi=np.where((v<l[j])|(v>u[j]),lo-1,hi)
        ok=lo<=hi
        if not np.any(ok): return None
        A=np.column_stack((pre[ok],lo[ok]))
        dual=ok&(lo<hi)
        if np.any(dual): A=np.vstack((A,np.column_stack((pre[dual],hi[dual]))))
        return A

    def separates(sets,m,target):
        # LP only suggests normals. Every rejection is rechecked in integers.
        constraints=[]
        visited=set()
        g=len(m)
        d=np.zeros(4,dtype=np.int64)
        for it in range(65):
            val=0
            new=False
            for j,(A,mj) in enumerate(zip(sets,m)):
                p=A[(A@d).argmax()]
                val+=mj*int(p@d)
                key=(j,tuple(p))
                if key not in visited:
                    row=list(p)+[0]*g
                    row[4+j]=-1
                    constraints.append(row)
                    visited.add(key)
                    new=True
            if val < int(target@d): return True
            if not new: return False
            opt=linprog(list(-target)+m,A_ub=constraints,b_ub=np.zeros(len(constraints)),
                        bounds=[(-1,1)]*4+[(None,None)]*g,method='highs')
            if not opt.success or opt.fun>=-1.e-7: return False
            d=np.rint(opt.x[:4]*10**7).astype(np.int64)
        return False

    count=Counter()
    examples={}
    for K,r in profiles():
        count[K,'profiles']+=1
        q=divide(r)
        total=coeff((n-k)*r-n*q)
        for w in range(4):
            if K-(8-2*w)>168: continue
            # Endpoint has a positive face with w negatives, and its
            # opposite is negative. The preceding score is at most 168.
            P,M=F[w],F[8-w]
            if np.any(P>cap-r) or np.any(M>r): continue
            count[K,'shell edges']+=1
            sets,m=[],[]
            for nj,p0,m0 in [(8-w,P,0*M),(w,0*P,M),
                              (n-8,col(n-9,w),col(n-9,8-w))]:
                if not nj: continue
                # q counts minus in zero slice; r-q counts minus in one slice.
                l=np.maximum(m0,r-cap1+(P-p0))
                u=np.minimum(cap0-p0,r-(M-m0))
                A=rows(q,l,u)
                if A is None: break
                sets.append(A); m.append(nj)
            else:
                count[K,'all types nonempty']+=1
                if not separates(sets,m,total):
                    count[K,'not excluded']+=1
                    examples.setdefault(K,(w,tuple(map(int,r[:n//2+1]))))
    print('n',n,'seconds',round(time.monotonic()-start,1),flush=True)
    for K in (170,172,174,176):
        print(K,{key:count[K,key] for key in ('profiles','shell edges','all types nonempty','not excluded')},
              'first remaining edge',examples.get(K),flush=True)

for n in (16,17,18): screen(n)
```
