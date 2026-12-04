```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)
n=7
# Construct the normal fan of the unrestricted homogeneous-threshold oracle
# on 0 <= r0 <= ... <= r6 by exact double description. On each closed cone
# we will instead interpolate support bounds for the chamber's actual odd ideal.
rays=[tuple(int(i>=j) for i in range(n)) for j in range(n)]
index={r:i for i,r in enumerate(rays)}
tight=[127^(1<<j) for j in range(n)]
cones=[tuple(range(n))]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
for s in range(64):
    x=tuple(1-2*((s>>i)&1) for i in range(n))
    level=[dot(r,x) for r in rays]
    for i,z in enumerate(level):
        if z==0: tight[i]|=1<<(7+s)
    fresh=[]
    for C in cones:
        pos=[i for i in C if level[i]>0]; neg=[i for i in C if level[i]<0]
        if not pos or not neg:
            fresh.append(C);continue
        middle=[i for i in C if level[i]==0]
        for i in pos:
            for j in neg:
                eq=tight[i]&tight[j]
                if any(k!=i and k!=j and tight[k]&eq==eq for k in C):continue
                v=tuple(level[i]*b-level[j]*a for a,b in zip(rays[i],rays[j]))
                g=math.gcd(*v);v=tuple(a//g for a in v)
                k=index.get(v)
                if k is None:
                    k=len(rays);index[v]=k;rays.append(v);tight.append(eq|1<<(7+s))
                middle.append(k)
        fresh.extend([tuple(sorted(set(middle+pos))),tuple(sorted(set(middle+neg)))])
    cones=fresh
assert len(cones)==135
print("exact weight fan:",len(cones),"cones,",len(rays),"rays, max coord",max(r[-1] for r in rays),
      "cone ray counts",sorted(Counter(map(len,cones)).items()),flush=True)

# Degree exactly 6 implies that the lightest six fit. Enumerate just the
# extensions of this mandatory ideal; all seven singletons are also mandatory.
V=np.array([[(s>>i).bit_count() for i in range(n)] for s in range(128)],dtype=int)
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
base=dn[63]|dn[64]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def ints(xs):
    fs=[Fraction(float(x)).limit_denominator(10000) for x in xs]
    d=math.lcm(*(f.denominator for f in fs))
    return np.array([f.numerator*(d//f.denominator) for f in fs],dtype=np.int64)
rows=[]
for K in walk(((1<<127)-1)&~base,base):
    ms=tuple(s for s in range(128) if (up[s]&K)==1<<s)
    ns=tuple(s for s in range(128) if (dn[s]&~K)==1<<s)
    H=(V[list(ns),None,:]-V[np.array(ms)[None,:],:]).reshape(-1,n)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1})
    if lp.success:
        z=ints(lp.x)
        assert np.all(z>=0) and np.min(H@z)>0
        rows.append((K,ms))
    else:
        dl=linprog(np.zeros(len(H)),A_ub=H.T,b_ub=np.zeros(7),A_eq=[np.ones(len(H))],
                   b_eq=[1],method="highs-ds",options={"threads":1})
        y=ints(dl.x)
        assert min(y)>=0 and max(y)>0 and max(y@H)<=0
assert len(rows)==1111

sgn=np.array([[1-2*((s&x).bit_count()%2) for x in range(64)] for s in range(128)],dtype=np.int64)
R=np.array(rays,dtype=np.int64)
field=R@sgn[[1<<i for i in range(7)]]
odd=sum(1<<s for s in range(128) if s.bit_count()%2)
# Integer-only Walsh L1 dual descent. E f L does not change on adding any
# linear combination of absent characters. Locally minimizing in one integer
# direction amounts to a median; no optimization status is trusted.
D=16*64
@lru_cache(None)
def raybounds(F):
    A=field*16
    cols=[s for s in range(128) if F>>s&1]
    for it in range(8):
        old=int(np.abs(A).sum())
        for s in (cols if it%2==0 else reversed(cols)):
            B=A*sgn[s]
            B.partition([31,32],axis=1)
            lo=B[:,31];hi=B[:,32]
            v=np.where(lo>0,lo,np.minimum(hi,0))
            A-=v[:,None]*sgn[s]
        if int(np.abs(A).sum())==old:break
    return np.abs(A).sum(axis=1)

# On a cone r=sum lambda_j v_j, h(r)<=sum lambda_j h(v_j).
# A mask mixture pays the interpolant if the quadratic-form comparison
# holds entrywise for all pairs of generating rays, since lambda_j>=0.
pairs=[[(i,j) for p,i in enumerate(C) for j in C[p:]] for C in cones]
I,J=np.array([p for block in pairs for p in block]).T
starts=np.cumsum([0]+[len(block) for block in pairs[:-1]])
M=np.array([[(s>>i)&1 for i in range(7)] for s in range(128)],dtype=np.int64)
cost=D**2*(M@(R[I]*R[J]).T)
assert int(max(R.ravel()))<100 and int(np.max(cost))<10**13
@lru_cache(None)
def gaps(F):
    h=raybounds(F)
    return cost-h[I]*h[J]
def passed(g):return np.minimum.reduceat(g,starts)>=0
hits=Counter();missing=Counter();cert=[]
for K,ms in rows:
    G=gaps(odd&~K)
    done=np.zeros(len(cones),dtype=bool)
    proof=[]
    def use(terms,g):
        t=passed(g)&~done
        if t.any():
            proof.append((terms,np.flatnonzero(t).tolist()))
            done[t]=True
    for m in ms:use(((m,1),),G[m])
    if done.all():
        hits["single masks cone by cone"]+=1
    else:
        for a,b in [(1,1),(1,3),(3,1),(1,2),(2,1)]:
            for m,k in combinations(ms,2):
                use(((m,a),(k,b)),a*G[m]+b*G[k])
                if done.all():break
            if done.all():break
        if done.all():hits["needed two-mask mixture"]+=1
        else:hits["residual"]+=1
    missing[int((~done).sum())]+=1
    if done.all():cert.append((hex(K),proof))
    # Bound memory independently of the number of different odd ideals.
    if gaps.cache_info().currsize>=8:gaps.cache_clear()
print("seven active coordinates, degree-six chambers:",dict(hits),flush=True)
print("distribution (#uncertified cones, chambers):",sorted(missing.items()))
print("different odd dual problems:",raybounds.cache_info().currsize,
      "complete-certificate digest:",hashlib.sha256(json.dumps(cert).encode()).hexdigest(),
      "seconds:",round(time.monotonic()-start,1))
```
