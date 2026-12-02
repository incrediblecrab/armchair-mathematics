```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, gcd, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

# Optimize the original through-A flag score, not the full elongation score.
# All pruning bounds are integer certificates; floating LP only proposes prices.
start = monotonic()
X = 1 << 110
C = [(-1)**j * ((X**(j+1)-1)//(X-1)) for j in range(21)]
A = [(-X)**j for j in range(21)]
DB = [1]
for q in range(1,21):
    DB.append(-sum(comb(q,j)*C[q-j]*DB[j] for j in range(q)))

@cache
def layer(P,q):
    if not P or P[-1][1] == 0:
        return (DB[q],)
    m,s = P[-1]
    lo = [0]*s
    for k in range(min(m,s-1)+1):
        for j,z in enumerate(layer(P[:-1],q+k)[:s-k]):
            lo[j+k] += comb(m,k)*z
    top = -sum(v*C[s-j] for j,v in enumerate(lo))
    for k in range(q):
        top -= comb(q,k)*sum(z*C[s+q-j-k] for j,z in enumerate(layer(P,k)))
    return (*lo,top)

def nested(n,a,b,c):
    P = ((n-c,n-c-1),(c-b,n-b-2),(b-a,n-a-3),(a,n-5))
    r = n-5
    L = layer(P,0)
    h = sum(L[j]*(A[r-j]-C[r-j]) for j in range(r))
    co = []
    for _ in range(r):
        h,z = divmod(h,X)
        co.append(z)
    assert h == 0 and co == co[::-1]
    g = []
    for k in range((r-1)//2+1):
        g.append(co[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    return g

def calibration(n):
    w = {}
    for a,b,c in combinations(range(2,n),3):
        caps,ends,sizes = (2,3,4),(a,b,c,n),(a,b-a,c-b,n-c)
        cnt = Counter()
        def visit(t,path,ways):
            if len(path)==4:
                cnt[path[1:]] += ways
                return
            i = max((i for i in range(3) if sum(t[:i+1])==caps[i]), default=-1)
            for j in range(i+1,4):
                if t[j]==sizes[j]: continue
                u=t.copy()
                u[j]+=1
                last=max((i for i in range(3) if sum(u[:i+1])==caps[i]), default=-1)
                visit(u,(*path,(ends[last] if last>=0 else 0)+sum(u[last+1:])),
                      ways*(sizes[j]-t[j]))
        visit([0]*4,(),1)
        for (i,j,k),v in cnt.copy().items():
            f=(i-1)*(j-i)*(k-j)
            assert v%f==0
            cnt[i,j,k]=v//f
        g=nested(n,a,b,c)
        pivot=cnt.pop((a,b,c))
        for key,mult in cnt.items():
            for j,z in enumerate(w[key]):
                g[j]-=mult*z
        w[a,b,c]=tuple(Fraction(z,pivot) for z in g)
    den=lcm(*(z.denominator for v in w.values() for z in v))
    layer.cache_clear()
    return den,{k:tuple(int(den*z) for z in v) for k,v in w.items()}

@cache
def parts(n,lo=1):
    if not n: return ((),)
    return tuple((i,)+p for i in range(lo,n+1) for p in parts(n-i,i))

def optimize(n,V):
    best = None
    stats = Counter()
    def update(value,a,p,blocks):
        nonlocal best
        if best is None or value < best[0]:
            best=(value,a,p,tuple(blocks))

    # Order pencils by the independent-point relaxation, to find an incumbent early.
    pencils=[]
    for a in range(2,n-2):
        m=n-a
        lo={u:min(sum(V[a,a+u,a+u+t] for t in s) for s in parts(m-u) if len(s)>=2)
            for u in range(1,m-1)}
        for p in parts(m):
            if len(p)>=3:
                pencils.append((a*sum(lo[u] for u in p),a,p))
    for lower,a,p in sorted(pencils):
        if best is not None and lower>=best[0]: break
        stats['pencils opened']+=1
        k=len(p)
        edges=list(combinations(range(k),2))
        en={e:i for i,e in enumerate(edges)}
        pc=[a*(V[a,a+p[i],a+p[i]+p[j]]+V[a,a+p[j],a+p[i]+p[j]]) for i,j in edges]
        base=sum(pc)
        update(base,a,p,())
        candidates=[]
        representatives={}
        for size in range(3,k):  # forbid the rank-two quotient
            for B in combinations(range(k),size):
                ix=tuple(en[e] for e in combinations(B,2))
                b=sum(p[i] for i in B)
                save=sum(pc[i] for i in ix)-a*sum(V[a,a+p[i],a+b] for i in B)
                if save<=0: continue
                mask=sum(1<<i for i in ix)
                idx=len(candidates)
                candidates.append((B,ix,mask,save))
                representatives.setdefault(tuple(p[i] for i in B),idx)
                update(base-save,a,p,(B,))

        def solve(ids,value,blocks):
            if not ids: return
            stats['packing nodes']+=1
            g=gcd(*(candidates[i][3] for i in ids))
            prices={}
            for i in ids:
                B,ix,mask,w=candidates[i]
                z=(w+len(ix)-1)//len(ix)
                for e in ix:
                    prices[e]=max(prices.get(e,0),z)
            if value-(sum(prices.values())//g)*g>=best[0]: return
            ids=sorted(ids,key=lambda i:Fraction(candidates[i][3],len(candidates[i][1])),reverse=True)
            picked=[]
            used=total=0
            for i in ids:
                B,ix,mask,w=candidates[i]
                if not used&mask:
                    used|=mask
                    total+=w
                    picked.append(B)
            update(value-total,a,p,blocks+tuple(picked))
            if value-(sum(prices.values())//g)*g>=best[0]: return
            if len(ids)==1: return
            ixlist=[candidates[i][1] for i in ids]
            rows=[e for ix in ixlist for e in ix]
            ptr=np.cumsum([0]+[len(ix) for ix in ixlist])
            mat=csc_matrix((np.ones(len(rows)),rows,ptr),shape=(len(edges),len(ids)))
            weights=[candidates[i][3]//g for i in ids]
            scale=max(weights)
            sol=linprog([-w/scale for w in weights],A_ub=mat,b_ub=np.ones(len(edges)),
                        bounds=(0,None),method='highs')
            assert sol.success
            stats['LP proposals']+=1
            # Integerize a dual proposal; repair every inequality exactly.
            unit=1<<28
            price=[max(0,round(-z*scale*unit)) for z in sol.ineqlin.marginals]
            missing=max(0,max((w*unit-sum(price[e] for e in ix)+len(ix)-1)//len(ix)
                              for w,ix in zip(weights,ixlist)))
            bound=(sum(price[e]+missing for e in prices)//unit)*g
            if value-bound>=best[0]: return
            j=min(range(len(ids)),key=lambda j:abs(sol.x[j]-.5))
            i=ids[j]
            B,ix,mask,w=candidates[i]
            update(value-w,a,p,blocks+(B,))
            solve([h for h in ids if not candidates[h][2]&mask],value-w,blocks+(B,))
            solve(ids[:j]+ids[j+1:],value,blocks)

        # Fix a largest chosen block up to weight-preserving permutations.
        # Rank-three feasibility is now exactly disjointness of covered pairs.
        for i in sorted(representatives.values(),key=lambda i:-candidates[i][3]):
            B,ix,mask,w=candidates[i]
            ids=[j for j,(B1,ix1,mask1,w1) in enumerate(candidates)
                 if len(B1)<=len(B) and not mask1&mask]
            solve(ids,base-w,(B,))
    return best,dict(stats)

seps={10:(1,),11:(4,),12:(8,1),13:(16,2),14:(32,4,1)}
for n,ds in seps.items():
    den,W=calibration(n)
    d=(n-6)//2
    for j,D in enumerate(ds,1):
        sign=(-1)**j
        V={k:sign*sum(z*(-1)**i*D**(d-i) for i,z in enumerate(v)) for k,v in W.items()}
        best,stats=optimize(n,V)
        z,a,p,B=best
        print("n",n,"t",-Fraction(1,D),"sharp signed through-A score",Fraction(z,den*D**d),
              "a",a,"weights",p,"large blocks",B,"search",stats,
              "sec",round(monotonic()-start,1),flush=True)
```
