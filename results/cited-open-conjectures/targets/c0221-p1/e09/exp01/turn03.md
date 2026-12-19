```python
from itertools import permutations, combinations_with_replacement
from math import lcm
import numpy as np
import time

p=1009
def wall(n):
    ps=list(permutations(range(n)))
    ts=list(combinations_with_replacement(range(n),3))
    ix={t:i for i,t in enumerate(ts)}
    pi={a:i for i,a in enumerate(ps)}
    w=len(ts); N=w*len(ps)
    E={}; checks=[]; det=1
    for i,a in enumerate(ps):
        for l,(v,z) in enumerate(zip(a,a[1:])):
            if v>z: continue
            j=pi[a[:l]+(z,v)+a[l+2:]]
            for t in combinations_with_replacement(range(n),2):
                k=ix[tuple(sorted(t+(v,)))]; h=ix[tuple(sorted(t+(z,)))]
                cols=(i*w+k,j*w+h,j*w+k,i*w+h)
                checks.append(cols)
                r={cols[0]:1,cols[1]:1,cols[2]:p-1,cols[3]:p-1}
                while r:
                    c=max(r); b=r[c]
                    if c not in E:
                        inv=pow(b,-1,p)
                        E[c]={f:y*inv%p for f,y in r.items()}
                        det=det*b%p
                        break
                    for f,y in E[c].items():
                        e=(r.get(f,0)-b*y)%p
                        if e: r[f]=e
                        else: r.pop(f,None)
    free=sorted(set(range(N))-set(E)); h=len(free)
    H=np.zeros((N,h),dtype=np.int32)
    H[free,np.arange(h)]=1
    for c,row in sorted(E.items()):
        f=[j for j in row if j!=c]
        if f:
            H[c]=-(np.array([row[j] for j in f],dtype=np.int64)@H[f])%p
    checks=np.array(checks)
    # Recover and verify each free-coordinate vector over Z, not just mod p.
    todo=np.ones(h,dtype=bool); scales={}
    for s in (1,2,3,6,12,24,60,120):
        ids=np.flatnonzero(todo)
        if not len(ids): break
        Z=(s*H[:,ids]+p//2)%p-p//2
        ok=np.ones(len(ids),dtype=bool)
        for group in np.array_split(checks,10):
            a,b,c,d=group.T
            ok &= (Z[a]+Z[b]-Z[c]-Z[d]==0).all(axis=0)
        todo[ids[ok]]=False
        scales[s]=int(ok.sum())
    print("wall",n,"size",(len(checks),N),"pivots",len(E),"pivot product",det,
          "nullity",h,"verified integer lifts",scales,"unrecovered",int(todo.sum()),flush=True)
    # Endpoint evaluation on all permutations of (0,...,n-1), x=1+b.
    M=np.empty((len(ps),len(ps)),dtype=np.int64)
    for i,b in enumerate(ps):
        for j,a in enumerate(ps):
            val=1; total=0
            for z in a:
                total+=1+b[z]
                val=val*(1+b[z])*pow(total,-1,p)%p
            M[i,j]=val
    det=1
    for k in range(len(ps)):
        ids=np.flatnonzero(M[k:,k])
        if not len(ids): det=0; break
        j=k+ids[0]
        if j!=k: M[[k,j]]=M[[j,k]]; det=-det
        v=int(M[k,k]); det=det*v%p
        M[k+1:,k:]=(M[k+1:,k:]-(M[k+1:,k]*pow(v,-1,p)%p)[:,None]*M[k,k:])%p
    print("endpoint",n,det%p,flush=True)

for n in (5,4):
    st=time.monotonic(); wall(n); print("seconds",round(time.monotonic()-st,2),flush=True)
```
