```python
from math import comb, isqrt
from functools import lru_cache
import numpy as np

# Prime-power row coupling. If (i,s) is forbidden, s = r^a a prime
# power, then every Newton coefficient of small-block order >= i is
# constant mod r along k = c mod s. Indeed binom(k+s,j) = binom(k,j)
# mod r for j < s. This couples entire Boolean slice types, not just
# their top difference. Maximize the gain exactly on each coupled chain.
@lru_cache(None)
def axis(n):
    w = [comb(n,k)*(n-2*k) for k in range(n+1)]
    for d in range(1,n+1):
        col = [tuple((-1)**(j-k)*comb(j,k) if k<=j else 0
                     for j in range(d+1,n+1)) for k in range(n+1)]
        def half(lo,hi):
            H=[((0,)*(n-d),0)]
            for k in range(lo,hi):
                H += [(tuple(x+y for x,y in zip(z,col[k])),a+w[k]) for z,a in H]
            return H
        L={}
        m=(n+1)//2
        for z,a in half(0,m):
            L[z]=max(L.get(z,a),a)
        if any((v:=L.get(tuple(-x for x in z))) is not None and v+a>0
               for z,a in half(m,n+1)):
            assert sum(map(abs,w))**2<=4**n*d
            return d

@lru_cache(None)
def rows(p):
    u=((np.arange(2**(p+1),dtype=np.int64)[:,None]>>np.arange(p+1))&1)
    w=np.array([comb(p,l) for l in range(p+1)],dtype=np.int64)
    m=(2*u-1)@w
    b=(2*u-1)@(w*(p-2*np.arange(p+1)))
    diff=np.stack([np.diff(u,n=i,axis=1)[:,0] for i in range(p+1)],axis=1)
    return m,b,diff

@lru_cache(None)
def signatures(p,r,i):
    a=rows(p)[2][:,i:]%r
    _,idx=np.unique(a,axis=0,return_inverse=True)
    order=np.argsort(idx,kind="stable")
    start=np.r_[0,np.flatnonzero(np.diff(idx[order]))+1]
    return order,start

@lru_cache(None)
def steps(q):
    out=[]
    for r in range(2,q+1):
        if any(r%h==0 for h in range(2,isqrt(r)+1)):
            continue
        s=r
        while s<=q:
            out.append((r,s))
            s*=r
    return out

@lru_cache(maxsize=20000)
def chain_bound(p,q,r,s,i,wp,wq):
    # wp,wq are endpoint weights on small-block and row coordinates.
    order,start=signatures(p,r,i)
    m,b,_=rows(p)
    m=m[order]; b=b[order]
    val=0
    for c in range(s):
        acc=None
        for k in range(c,q+1,s):
            term=comb(q,k)*np.maximum.reduceat(wq*(q-2*k)*m+wp*b,start)
            acc=term if acc is None else acc+term
        val+=int(max(acc))
    return val

def envelope(p,q,wp,wq):
    return sum(comb(p,l)*comb(q,k)*abs(wp*(p-2*l)+wq*(q-2*k))
               for l in range(p+1) for k in range(q+1))

# Ratio t in [lo/den, hi/den] is the weight on the p-coordinates.
# Take an upper bound on the aligned gain at hi and a lower bound
# on every supported cost at lo. Each inferred forbidden corner
# applies to every strict witness on the whole closed interval.
def interval(p,q,lo,hi,den):
    N=2**(p+q)
    H=envelope(p,q,hi,den)
    axis2=N*N*max(den**2*axis(q),lo**2*axis(p))
    while H*H>axis2:
        old=H
        for P,Q,w,v,u,z in [(p,q,hi,den,lo,den),(q,p,den,hi,den,lo)]:
            if P>12:
                continue
            for r,s in steps(Q):
                # min i >= 0 with N^2*(i*u^2+s*z^2) >= H^2
                rem=H*H-N*N*s*z*z
                if rem<=0:
                    i=0
                elif u:
                    i=(rem+N*N*u*u-1)//(N*N*u*u)
                else:
                    continue
                if i<=P:
                    H=min(H,chain_bound(P,Q,r,s,i,w,v))
                    if H*H<=axis2:
                        return False
        if H==old:
            return True
    return False

def run(p,q,den=64):
    left=[]
    def visit(lo,hi):
        if not interval(p,q,lo,hi,den):
            return
        if hi-lo==1:
            left.append(lo)
        else:
            mid=(lo+hi)//2
            visit(lo,mid); visit(mid,hi)
    visit(0,den)
    runs=[]
    for lo in left:
        if runs and runs[-1][1]==lo:
            runs[-1]=(runs[-1][0],lo+1)
        else:
            runs.append((lo,lo+1))
    return runs

for n in range(12,25):
    for p in range(5,n//2+1):
        q=n-p
        print((p,q),"unresolved t<=1 bins /64:",run(p,q),
              "reciprocal:",run(q,p) if p!=q else "same",flush=True)
```
