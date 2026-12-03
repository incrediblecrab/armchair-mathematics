```python
import math
import time
from fractions import Fraction
from functools import lru_cache
from collections import Counter, defaultdict

import numpy as np
from scipy.optimize import linprog

# Re-root the odd lift at *every* input, not just its distinguished input.
# This matters for turn 14: its only surviving peripheral profile has
# central coefficient zero and already wins at equal weights. Any nonzero
# peripheral singleton could instead be central, giving a contradiction.
@lru_cache(None)
def C(m):
    return np.array([math.comb(m,j) for j in range(m+1)],dtype=np.int64)

@lru_cache(None)
def ends(m):
    return np.array([0,1,2,m-2,m-1,m])

@lru_cache(None)
def profiles(m):
    E=ends(m).tolist()
    coeff=[]
    for j in range(m+1):
        a=[Fraction(int(C(m)[j]),int(C(m)[t]))*math.prod(
           Fraction(j-s,t-s) for s in E if s!=t) for t in E]
        q=math.lcm(*(x.denominator for x in a))
        coeff.append((np.array([int(x*q) for x in a]),q))
    base=np.array([(i,j) for i in range(C(m)[2]+1) for j in range(C(m)[2]+1)])
    en=np.empty((len(base),6),dtype=np.int64)
    en[:,0]=0
    en[:,2:4]=base
    inner=sorted(set(range(m+1))-set(E),key=lambda j:-coeff[j][1])
    out=[]
    for last in (0,1):
        en[:,5]=last
        for s in range(m+1):
            en[:,1]=s
            for t in range(m+1):
                en[:,4]=t
                v=en
                for j in inner:
                    a,q=coeff[j]; z=v@a
                    v=v[(z>=0)&(z<=C(m)[j]*q)&(z%q==0)]
                    if not len(v): break
                if len(v): out.append(np.column_stack([v@a//q for a,q in coeff]))
    return np.vstack(out)

@lru_cache(None)
def level5(m):
    return np.array([sum((-1)**i*math.comb(j,i)*math.comb(m-j,5-i)
                    for i in range(max(0,5+j-m),min(j,5)+1)) for j in range(m+1)])

@lru_cache(None)
def bucket(m,last,t):
    v=profiles(m)
    return np.vstack((v[(v[:,-1]==last)&(v[:,-2]==t)],
        C(m)-v[(v[:,-1]==1-last)&(v[:,-2]==m-t)]))

def split(n):
    m=len(n)-1
    v=np.vstack([bucket(m-1,int(n[-1]),t) for t in (int(n[-2]),int(n[-2])-1)
                 if 0<=t<m])
    high=np.minimum(C(m-1),n[1:])
    low=np.maximum(0,n[1:]-np.r_[C(m-1)[1:],0])
    v=v[np.all((v>=low)&(v<=high),axis=1)]
    u=n[:-1]-np.column_stack((np.zeros(len(v),dtype=int),v[:,:-1]))
    ok=((u-v)@level5(m-1)==0)
    return u[ok],v[ok]

def sep(G):
    if not len(G): return True
    if np.any(G.min(0)>0) or np.any(G.max(0)<0): return True
    if np.any(np.all(G==0,axis=1)): return False
    scale=np.maximum(1,np.abs(G).max(0))
    sol=linprog(np.zeros(G.shape[1]),A_ub=G/scale,b_ub=-np.ones(len(G)),
                bounds=(None,None),method="highs")
    if sol.success:
        z=sol.x/scale
        q=np.rint(z*(10**9/max(abs(z)))).astype(np.int64)
        if int(abs(q).max())*int(abs(G).max())*G.shape[1]<2**63 and max(G@q)<0:
            return True
    return False

def run(n,limit):
    st=time.monotonic()
    m=n-1
    P=profiles(m)
    D=1<<m
    B=(C(m)-2*P)@np.column_stack((np.ones(m+1,dtype=int),m-2*np.arange(m+1)))
    # All singleton signs the same after input reflections.
    ids=np.flatnonzero((B[:,0]*B[:,1]>=0)&((B.sum(1))**2>5*D*D))
    groups=defaultdict(list)
    for i in ids:
        p=P[i]
        # Counts on the whole odd cube: plus face p, minus face complement-reverse(p).
        N=np.r_[p,0]+np.r_[0,C(m)-p[::-1]]
        groups[tuple(N)].append(i)
    counts=Counter()
    survivors=[]
    for key,ii in groups.items():
        if time.monotonic()-st>limit:
            counts["unfinished groups"]=len(groups)-counts["groups processed"]
            break
        counts["groups processed"]+=1
        N=np.array(key)
        ps=P[ii]
        J=ends(m)
        G=n*ps[:,J]-(n-J)*N[J]
        if sep(G):
            counts["central incidence exclusions"]+=1
            continue
        index={tuple(p[J]):t for t,p in enumerate(ps)}
        local=[]
        L=ends(m-1)
        for p in ps:
            u,v=split(p)  # p is the +i face; u is ++ij and v is +-ij.
            # Oddness determines -+ij from +-ij, hence the +j face is forced.
            opp=C(m-1)-v[:,::-1]
            pj=np.column_stack((u,np.zeros(len(v),dtype=int)))+np.column_stack((
                np.zeros(len(v),dtype=int),opp))
            ty=np.array([index.get(tuple(row),-1) for row in pj[:,J]],dtype=int)
            ok=ty>=0
            local.append((ty[ok],m*v[ok][:,L]-(L+1)*p[L+1]))
        live=np.ones(len(ps),dtype=bool)
        while True:
            keep=live.copy()
            for t in np.flatnonzero(live):
                ty,V=local[t]
                if sep(V[live[ty]]): keep[t]=False
            if np.array_equal(live,keep): break
            live=keep
        if sep(G[live]):
            counts["pair incidence exclusions"]+=1
        else:
            counts["open"]+=1
            survivors.append((N.tolist(),int(live.sum()),sorted(set(B[np.array(ii)[live],0].tolist()))))
    print("Odd quintic, total arity",n,"candidate diagonal groups",len(groups),
          "central-face profiles",len(ids),dict(counts),"seconds",round(time.monotonic()-st,1),
          flush=True)
    for rec in survivors[:4]: print("  unresolved (N, number of types, central numerators):",rec,flush=True)

for n,lim in [(15,30),(16,55),(17,65),(18,70)]:
    run(n,lim)
```
