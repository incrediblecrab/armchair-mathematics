```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack

# Full-cube orbit LP for m=10. A distribution over relabelings of ANY
# table, not just an invariant table, supplies feasible marginals.
@lru_cache(None)
def facets(U,D,v,w):
    def ok(a,b):
        z=v*a+w*b
        return z*z < 10
    hull=[]
    for a in range(U+1):
        if not ok(a,0): break
        b=next(j for j in range(D,-1,-1) if ok(a,j))
        while len(hull)>=2:
            x,y=hull[-2]; z,t=hull[-1]
            if (t-y)*(a-z)>(b-t)*(z-x): break
            hull.pop()
        hull.append((a,b))
    fs={(1,0,hull[-1][0]),(0,1,hull[0][1])}
    for (a,b),(c,d) in zip(hull,hull[1:]):
        x,y=b-d,c-a
        g=gcd(x,y); x//=g; y//=g
        fs.add((x,y,x*a+y*b))
    return fs

@lru_cache(None)
def cube(profile):
    kinds=[(k,c) for k,c in enumerate(profile,1) if c]
    def bins(k,c):
        if k==0: yield (c,); return
        for a in range(c+1):
            for rest in bins(k-1,c-a): yield (a,)+rest
    states=list(product(*(tuple(bins(k,c)) for k,c in kinds)))
    idx={s:i for i,s in enumerate(states)}
    depth=[]; bounds=[]; edge=[]; adj=[[] for _ in states]
    for i,s in enumerate(states):
        depth.append(sum(j*a for row in s for j,a in enumerate(row)))
        occupied=sum(sum(row[1:]) for row in s)
        val=int(any(row[-1] for row in s))
        bounds.append((val,val) if occupied<=1 else (0,1))
        for t,((k,c),row) in enumerate(zip(kinds,s)):
            for j in range(k):
                if not row[j]: continue
                new=list(row); new[j]-=1; new[j+1]+=1
                y=idx[s[:t]+(tuple(new),)+s[t+1:]]
                e=len(edge); edge.append((i,y))
                adj[i].append((0,(k-j)*row[j],e))
                adj[y].append((1,(j+1)*new[j+1],e))
    N=len(states); E=len(edge); V=N+2*E
    rr=[];cc=[];dd=[]
    for e,(i,j) in enumerate(edge):
        rr.extend([e]*4); cc.extend([i,j,N+2*e,N+2*e+1]); dd.extend([1,-1,1,-1])
    eq=coo_matrix((dd,(rr,cc)),shape=(E,V),dtype=np.int64).tocsr()
    box=np.array(bounds+[(0,1)]*(2*E),dtype=np.int64)
    return depth,adj,eq,box

def test(profile,l,H):
    depth,adj,eq,box=cube(profile)
    n=sum(k*c for k,c in enumerate(profile,1))
    N=len(depth); V=len(box)
    rr=[]; cc=[]; dd=[]; rhs=[]
    for i,ds in enumerate(adj):
        for out,(v,w) in enumerate(((F(1),l),(H,F(1)))):
            for a,b,k in facets(n-depth[i],depth[i],v,w):
                row=len(rhs)
                for down,count,e in ds:
                    coeff=count*(b if down else a)
                    if coeff:
                        rr.append(row); cc.append(N+2*e+(down^out)); dd.append(coeff)
                if k:
                    rr.append(row);cc.append(i);dd.append(-k if out else k)
                rhs.append(0 if out else k)
    A=coo_matrix((dd,(rr,cc)),shape=(len(rhs),V),dtype=np.int64).tocsr()
    rhs=np.array(rhs,dtype=np.int64)
    res=linprog(np.r_[np.zeros(V),1],
        A_ub=hstack([A,-np.ones((len(rhs),1))],format='csr'),b_ub=rhs,
        A_eq=hstack([eq,csr_matrix((eq.shape[0],1))],format='csr'),b_eq=np.zeros(eq.shape[0]),
        bounds=np.vstack([box,[0,np.inf]]),method='highs',
        options={'time_limit':6})
    if not res.success: return '?'
    if res.fun<1e-8: return '.'
    for M in (10**6,10**9):
        mu=np.maximum(0,np.rint(-M*res.ineqlin.marginals)).astype(np.int64)
        nu=np.rint(-M*res.eqlin.marginals).astype(np.int64)
        if int(abs(A).sum())*int(mu.max())+int(abs(eq).sum())*int(abs(nu).max()) >= 2**62:
            continue
        z=A.T@mu+eq.T@nu
        gap=sum(int(u)*int(ab[0 if u>=0 else 1]) for u,ab in zip(z,box))-sum(
            int(a)*int(b) for a,b in zip(mu,rhs))
        if gap>0: return 'X'
    return '?'

# For r >= sqrt(10) or r <= 1/sqrt(10), a descending output edge is
# forbidden at one endpoint, so g is monotone. At a maximal false input
# the omitted coordinates hit every pinned block and all are sensitive
# upward. Hence those extremes cannot produce a seed.
cuts=[F(3,10),F(1,2),F(3,4),F(1),F(5,4),F(3,2),F(2),F(5,2),F(3),F(16,5)]
print("closed interval endpoints:",*[str(x) for x in cuts],flush=True)
print("X = exact infeasibility; . = relaxation feasible; ? = solver inconclusive",flush=True)
T=monotonic()
for profile in [(0,10,0),(0,0,10),(3,7,0),(3,0,7),(0,5,5),(2,8,0),(2,0,8),
                (1,9,0),(1,0,9),(3,4,3),(0,7,3),(0,3,7)]:
    cells=[]
    for l,h in zip(cuts,cuts[1:]):
        if monotonic()-T>265: break
        cells.append(test(profile,l,1/h))
    print(profile,''.join(cells),'orbits',len(cube(profile)[0]),'elapsed',round(monotonic()-T,1),flush=True)
    if monotonic()-T>265: break
```
