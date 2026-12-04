```python
from math import comb, lcm, isqrt
from fractions import Fraction
from itertools import product
from functools import lru_cache
from collections import Counter, defaultdict
import numpy as np
from scipy.optimize import linprog
import time

# Test actual cofactor consistency, not just the integrality of a layer profile.
start=time.monotonic()
@lru_cache(None)
def profiles(n):
    J=(0,1,2,n-2,n-1,n)
    rows=[]
    for k in range(n+1):
        row=[]
        for i in J:
            a=Fraction(comb(n,k),comb(n,i))
            for j in J:
                if i!=j: a*=Fraction(k-j,i-j)
            row.append(a)
        rows.append(row)
    den=lcm(*(c.denominator for row in rows for c in row))
    M=np.array([[int(c*den) for c in row] for row in rows],dtype=np.int64)
    uv=np.indices((comb(n,2)+1,)*2).reshape(2,-1).T
    mid=uv@M[:,2:4].T
    hi=den*np.array([comb(n,k) for k in range(n+1)])
    out=[]
    for a,b,c,d in product(range(2),range(n+1),range(n+1),range(2)):
        y=mid+(a*M[:,0]+b*M[:,1]+c*M[:,4]+d*M[:,5])
        ok=np.all((y>=0)&(y<=hi)&(y%den==0),axis=1)
        if ok.any(): out.append(y[ok]//den)
    return np.vstack(out)

def power(N):
    n=N.shape[1]-1
    T=np.array([[(-1)**(j-k)*comb(n-k,j-k) if j>=k else 0
                 for j in range(n+1)] for k in range(n+1)],dtype=np.int64)
    A=N@T
    assert not np.any(A[:,6:])
    return A[:,:6].copy()

@lru_cache(None)
def buckets(n):
    B=profiles(n)
    return {(a,b):B[(B[:,-1]==a)&(B[:,-2]==b)]
            for a,b in product(range(2),range(n+1))}

@lru_cache(maxsize=20000)
def options(P):
    n=len(P)-1
    bs=buckets(n-1)
    B=np.concatenate([bs[P[-1],b] for b in (P[-2]-1,P[-2]) if (P[-1],b) in bs])
    for k in (0,n-2,1,n-3,2,n-4,*range(3,n-4)):
        # P[k+1] - B[k] is the other cofactor count A[k+1].
        B=B[(B[:,k]<=P[k+1])&(B[:,k]>=P[k+1]-comb(n-1,k+1))]
        if not len(B): break
    return B[:,[0,1,2,n-3,n-2,n-1]].copy()

def feasible(P,known=None):
    n=len(P)-1; J=(0,1,2,n-3,n-2,n-1)
    V=options(P)
    if not len(V): return False
    t=np.array([(k+1)*P[k+1] for k in J],dtype=np.int64)
    cnt=n
    if known is not None:
        t-=np.array([known[k] for k in J]); cnt-=1
    # t must be the sum of cnt rows. A separating hyperplane is sufficient.
    if np.any(t<cnt*V.min(0)) or np.any(t>cnt*V.max(0)): return False
    W=cnt*V-t
    if np.any(np.all(W==0,axis=1)): return True
    R=linprog([0]*6+[-1],A_ub=np.column_stack((W,np.ones(len(W)))),
              b_ub=np.zeros(len(W)),bounds=[(-1,1)]*6+[(None,None)],method='highs')
    if R.success and R.x[-1]>1e-7:
        w=np.rint(R.x[:6]*(1<<23)).astype(np.int64)
        if (W@w).max()<0: return False
    return True

def split(a):
    d=len(a)-1; l=[]; r=[]
    for i in range(d+1):
        l.append(a[0]<<(d-i)); r.append(a[-1]<<(d-i))
        a=[x+y for x,y in zip(a,a[1:])]
    return l,r[::-1]

def possible(h,v,scale,depth=0):
    # Closed intervals. False is an exact exclusion. True is only a lead.
    if min(h)>0 or max(h)<0: return False
    if max(v)<=isqrt(5*scale**2): return False
    if (h[0]*h[-1]<=0 and min(v)>isqrt(5*scale**2)) or depth==26: return True
    a,b=split(h); c,d=split(v)
    scale <<= len(v)-1
    return possible(a,c,scale,depth+1) or possible(b,d,scale,depth+1)

def bern(d,l,r,M):
    # Power coefficients -> Bernstein coefficients scaled by 60*M^d.
    return np.array([[sum((60//comb(d,k))*comb(i,k)*comb(j,k)*
                       l**(j-k)*(r-l)**k*M**(d-j) for k in range(min(i,j)+1))
                      for i in range(d+1)] for j in range(d+1)],dtype=np.int64)

N=profiles(12); A=power(N)
H=A@bern(5,0,1,1)-12*np.arange(6)
V=(A[:,1:]*np.arange(1,6))@bern(4,0,1,1)
cand=np.flatnonzero((H.min(1)<=0)&(H.max(1)>=0)&(np.abs(V).max(1)>isqrt(5*60**2)))
diag=[]
for i in cand:
    h=H[i].tolist()
    # Ignore p=0,1 here, as in turn 5.
    if (min(h)>=0 and max(h)>0) or (max(h)<=0 and min(h)<0): continue
    if any(possible(h,(sg*V[i]).tolist(),60) for sg in (-1,1)):
        diag.append(int(i))
print("diagonal leads incl. depth-cutoffs",len(diag),
      "surviving cofactor incidence",
      [(N[i].tolist(),len(options(tuple(N[i])))) for i in diag if feasible(tuple(N[i]))],
      "seconds",round(time.monotonic()-start,1),flush=True)

# The omitted endpoint from turn 6 needs no LP: for 0<p<=1/128 at a fixed
# point g(0)=0, N1<=1, since (1-p)^12>p and 2p(1-p)^11>p. A derivative
# zero at p=0 has magnitude <=11p there by coupling to the zero input
# (the one nonzero derivative is always <=1). Thus L<=1+132/128<sqrt(5).

B=profiles(11); U=power(B)
groups=[np.flatnonzero(U[:,5]==t) for t in np.unique(U[:,5])]
assert sum(len(g)**2 for g in groups)==479894810
# For the exceptional variable's cofactors a and b, test the oriented gain
# G=(1-p)a'+p b'-(b-a), NOT the diagonal derivative. Also test -G.
# Turn 6 already covered the complement of the two intervals below and
# the elementary endpoint region. We enlarge to convenient dyadic endpoints.
ha=np.pad(U,((0,0),(0,1)))-np.pad(U,((0,0),(1,0)))
ha[:,1]-=1
hb=np.pad(U,((0,0),(1,0)))
ga=U*(1-np.arange(6))+np.pad(U[:,1:]*np.arange(1,6),((0,0),(0,1)))
gb=U*(np.arange(6)-1)
def mm(X,M):
    assert int(np.abs(X).max())*int(np.abs(M).max())*X.shape[1]<2**63-1
    return X@M

@lru_cache(maxsize=20000)
def feas11(i): return feasible(tuple(B[i]))

def combine(a,b):
    return tuple(np.pad(a,(0,1))+np.pad(b,(1,0)))

for l,r in ((31,32),(20,22)):
    # [31/64,1/2] covers z*256 in [0,7]; [20/64,22/64] covers [80,93].
    M=64
    hm=bern(6,l,r,M); gm=bern(5,l,r,M)
    HA=mm(ha,hm); HB=mm(hb,hm); GA=mm(ga,gm); GB=mm(gb,gm)
    scale=60*M**5; cut=isqrt(5*scale**2)
    counts=Counter(); surviving=[]; byprofile=set()
    for sg in (1,-1):
        av=(sg*GA).max(1); bv=(sg*GB).max(1)
        for g in groups:
            order=g[np.argsort(bv[g])]
            off=np.searchsorted(bv[order],cut-av[g],side='right')
            for pos in np.flatnonzero(off<len(g)):
                i=int(g[pos]); js=order[off[pos]:]
                hv=HA[i]+HB[js]
                good=(hv.min(1)<=0)&(hv.max(1)>=0)
                js=js[good]; hv=hv[good]
                if not len(js): continue
                vv=sg*(GA[i]+GB[js])
                good=vv.max(1)>cut
                for j,h,v in zip(js[good],hv[good],vv[good]):
                    j=int(j); counts['Bernstein boxes']+=1
                    if not possible(h.tolist(),v.tolist(),scale): continue
                    counts['root leads']+=1
                    P=combine(B[i],B[j]); Pf=combine(B[j],B[i])
                    byprofile.add(P)
                    if counts['root leads']>20000 or time.monotonic()-start>265:
                        counts['incidence deferred']+=1; continue
                    if not feasible(P,tuple(B[j])): continue
                    counts['pass P']+=1
                    if not feasible(Pf,tuple(B[i])): continue
                    counts['pass reflected P']+=1
                    if not feas11(i) or not feas11(j): continue
                    counts['pass cofactors']+=1
                    if len(surviving)<3:
                        surviving.append((sg,B[i].tolist(),B[j].tolist()))
    print("exceptional slope, p*64 in", (l,r),dict(counts),
          "distinct root profiles",len(byprofile),"surviving examples",surviving,
          "seconds",round(time.monotonic()-start,1),flush=True)
```
