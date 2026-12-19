```python
from fractions import Fraction as F
from functools import cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

@cache
def tail(m,h):
    fair = F(sum(comb(m,j) for j in range(h+1)),2**m)
    best = F(int(m%2==0 and m//2<=h))
    for ones in range(min(m//2,h)+1):
        for free in range(1,m-ones+1):
            a,b=m-2*ones,2*free
            if 0<a<b:
                best=max(best,F(sum(comb(free,j)*a**j*(b-a)**(free-j)
                                    for j in range(min(free,h-ones)+1)),b**free))
    assert best==fair,(m,h,best,fair)
    return best

def cutdata(c,k):
    n,m,s=c*k,(c-1)*k,k-1
    N=n-s
    dp=np.full((N+1,s+1),10**7,dtype=np.int32)
    dp[0,0]=0
    for _ in range(c):
        nxt=dp.copy()
        for a in range(k+1):
            for b in range(min(s,k-a)+1):
                dest=nxt[a:,b:]
                np.minimum(dest,dp[:N+1-a,:s+1-b]+comb(a,2)+a*b,out=dest)
        dp=nxt
    def side(t,strong):
        # Indegrees for a source component, outdegrees on the entire
        # opposite side. A nonsingleton strong component uses at least
        # one outgoing and one incoming internal edge at each vertex.
        nontriv=int(strong and t>1)
        lo=nontriv
        hi=min(m//2, s+t-1-nontriv)
        cap=min(t*hi,comb(t,2)+s*t-int(dp[t,s]))
        assert lo*t<=cap
        return t,cap,lo,hi
    return [(side(t,True),side(N-t,False)) for t in (1,*range(3,N//2+1))]

def optimize(c,k):
    n,m=c*k,(c-1)*k
    M=m//2
    cuts=cutdata(c,k)
    # Choose nonnegative charges w[h] per root of semidegree <=h.
    # An affine minorant alpha-beta*d for each side gives a valid
    # obstruction charge by the side's upper bound on its degree sum.
    nv=M+4*len(cuts)
    rows=[]
    rhs=[]
    for j,sides in enumerate(cuts):
        joint={}
        for i,(t,cap,lo,hi) in enumerate(sides):
            a=M+4*j+2*i
            for d in range(lo,hi+1):
                row={h:-1 for h in range(d,M)}
                row.update({a:1,a+1:-d})
                rows.append(row); rhs.append(0)
            joint.update({a:-t,a+1:cap})
        rows.append(joint); rhs.append(-1)
    mat=lil_matrix((len(rows),nv))
    for i,row in enumerate(rows):
        for j,v in row.items():
            mat[i,j]=v
    # Fair probabilities for optimization alone; verify exactly below
    # only the thresholds that have positive weight.
    probs=[2*n*F(sum(comb(m,j) for j in range(h+1)),2**m) for h in range(M)]
    res=linprog([float(p) for p in probs]+[0]*(nv-M),
                A_ub=mat.tocsr(),b_ub=rhs,bounds=[(0,None)]*nv,method="highs")
    assert res.success,res.message
    weights=[max(F(0),F(float(x)).limit_denominator(10**6)) for x in res.x[:M]]
    # Certify from scratch using rational weights, independent of LP
    # feasibility/tolerances. The lower convex hull bounds the charge
    # on each side, including when its average degree is nonintegral.
    def lower(side):
        t,cap,lo,hi=side
        hull=[]
        for d in range(lo,hi+1):
            pt=(d,sum(weights[d:],F(0)))
            while len(hull)>=2:
                (x,y),(u,v)=hull[-2:]
                if (v-y)*(d-u)<(pt[1]-v)*(u-x):
                    break
                hull.pop()
            hull.append(pt)
        if cap==t*hi:
            return t*hull[-1][1]
        for (x,y),(u,v) in zip(hull,hull[1:]):
            if x*t<=cap<=u*t:
                return t*y+(cap-t*x)*(v-y)/(u-x)
        raise AssertionError(side)
    L=min(sum(lower(side) for side in sides) for sides in cuts)
    assert L>0
    E=sum(w*2*n*tail(m,h) for h,w in enumerate(weights) if w)
    return E/L, [(h,str(w/L)) for h,w in enumerate(weights) if w]

print("Two-sided cut charge: c k | rigorous failure probability upper | nonzero (threshold, normalized charge)")
for c,ks in [(5,range(2,16)),(6,range(2,6)),(7,[2]),(9,[2])]:
    for k in ks:
        p,weights=optimize(c,k)
        print(c,k,"|",p,"|",weights,flush=True)
```
