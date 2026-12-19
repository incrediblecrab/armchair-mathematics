```python
from fractions import Fraction as F
from functools import cache
from math import comb
import numpy as np
from scipy.optimize import linprog

# Refine the same cut certificate for c=5: the two sides must use the
# SAME separator occupancy, and numbers of roots in degree bins are integers.
def cut_fronts(c,k):
    n,s=c*k,k-1
    N=n-s
    states={(0,0):[(0,0)]}
    for i in range(c):
        new={}
        for (t,u),pairs in states.items():
            for a in range(min(k,N//2-t)+1):
                for z in range(min(k-a,s-u)+1):
                    if s-u-z>(c-i-1)*k:
                        continue
                    b=k-a-z
                    x,y=comb(a,2)+a*z,comb(b,2)+b*z
                    dest=new.setdefault((t+a,u+z),set())
                    dest.update((p+x,q+y) for p,q in pairs)
        states={}
        for key,pairs in new.items():
            frontier=[]
            for x,y in sorted(pairs):
                if not frontier or y<frontier[-1][1]:
                    frontier.append((x,y))
            states[key]=frontier
    cuts=[]
    for t in (1,*range(3,N//2+1)):
        u=N-t
        for x,y in states[t,s]:
            cuts.append(((t,int(t>1),min((c-1)*k//2,s+t-1-int(t>1)),
                          comb(t,2)+t*s-x),
                         (u,0,min((c-1)*k//2,s+u-1),comb(u,2)+u*s-y)))
    return cuts

@cache
def tail(m,h):
    fair=F(sum(comb(m,j) for j in range(h+1)),2**m)
    for ones in range(min(m//2,h)+1):
        for free in range(1,m-ones+1):
            a,b=m-2*ones,2*free
            if 0<a<b:
                assert sum(comb(free,j)*a**j*(b-a)**(free-j)
                           for j in range(min(free,h-ones)+1))*fair.denominator <= fair.numerator*b**free
    return fair

def experiment(c,k):
    n,m=c*k,(c-1)*k
    M=m//2
    cuts=cut_fronts(c,k)
    probs=[2*n*F(sum(comb(m,j) for j in range(h+1)),2**m) for h in range(M)]
    sides=set(side for pair in cuts for side in pair)
    shapes={}
    for t,lo,hi,cap in sides:
        shapes[lo,hi]=max(shapes.get((lo,hi),0),t)
    def separate(w):
        # Cost per root at clipped directed degree d. Its true semidegree
        # is at most d, so these are lower bounds on the observed charges.
        cost=list(map(int,np.cumsum(w[::-1])[::-1]))+[0]
        inf=10**14
        dp={}
        for (lo,hi),T in shapes.items():
            v=np.zeros(1,dtype=np.int64)
            parents=[None]
            for t in range(1,T+1):
                nv=np.full(t*hi+1,inf,dtype=np.int64)
                par=np.zeros(len(nv),dtype=np.int16)
                for d in range(lo,hi+1):
                    part=nv[d:d+len(v)]
                    val=v+cost[d]
                    idx=val<part
                    part[idx]=val[idx]
                    par[d:d+len(v)][idx]=d
                parents.append(par)
                v=nv
                for tt,l,h,cap in sides:
                    if (tt,l,h)!=(t,lo,hi):
                        continue
                    limit=min(cap,t*hi)
                    if limit<t*lo:
                        continue
                    j=int(np.argmin(v[:limit+1]))
                    val=int(v[j])
                    if val>=inf:
                        continue
                    hist=np.zeros(M+1,dtype=int)
                    for tt2 in range(t,0,-1):
                        d=int(parents[tt2][j])
                        hist[d]+=1
                        j-=d
                    assert j==0
                    counts=tuple(map(int,np.cumsum(hist)[:-1]))
                    assert sum(a*b for a,b in zip(w,counts))==val
                    dp[t,lo,hi,cap]=val,counts
        vals=[]
        for a,b in cuts:
            if a in dp and b in dp:
                vals.append((dp[a][0]+dp[b][0],
                             tuple(x+y for x,y in zip(dp[a][1],dp[b][1]))))
        return vals
    w=[1]*(M)
    cons=set()
    best=None
    for it in range(50):
        vals=separate(w)
        L=min(v for v,hist in vals)
        if L:
            E=sum(q*a for q,a in zip(probs,w))
            if best is None or E/L<best[0]:
                best=E/L,tuple(w),L
        extra={hist for v,hist in vals if it==0 or v<10**7}-cons
        if not extra:
            break
        cons.update(extra)
        res=linprog(list(map(float,probs)),A_ub=-np.array(sorted(cons)),
                    b_ub=-np.ones(len(cons)),bounds=[(0,1)]*M,method="highs")
        assert res.success,res.message
        w=[max(0,round(10**7*v)) for v in res.x]
    ratio,w,L=best
    for h,v in enumerate(w):
        if v:
            assert 2*n*tail(m,h)==probs[h]
    # The integer separator oracle, not the floating-point LP, certifies this.
    assert L==min(v for v,hist in separate(w))
    print("c,k",c,k,"joint cut types",len(cuts),"LP rows",len(cons),
          "failure upper",ratio,"passes",ratio<1,flush=True)
    if ratio<1:
        print("  integer certificate: L =",L,"threshold weights =",w,flush=True)

for k in (3,8,9,10,7,6,5,4,2):
    experiment(5,k)
```
