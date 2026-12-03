```python
from pathlib import Path
import tempfile, sys

work = Path(tempfile.mkdtemp(prefix="slice-pascal17-"))
source = r'''
from functools import cache
from math import comb
from pathlib import Path
import json
import numpy as np

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if t == 0: return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def scalarB(d,p,q):
    if min(p,q)==0: return K(d+p+q,max(p,q))
    s=d//2
    return 2*max(L(p+2*r,r)*L(q+2*(s-r),s-r) for r in range(s+1))

def analytic(d,p,q):
    n=d+p+q
    if not min(p,q): return K(n,max(p,q))
    if min(p,q)==1: return K(n-1,max(p,q))
    return min(K(n,p+q), (K(n,p)*K(n,q)) >> n)

def singles(s,m,B):
    # T(r,0): low Y ranks are unrestricted in the envelope. At boundary
    # rank (i,t+1), the tensor-Kneser Hoffman cap is the larger star.
    a=np.arange(m+1)
    out=B.copy()
    for r in range(s+1):
        t=s-r
        X=a+2*r
        Y=a+2*t+1
        def col(xs,f):
            return np.array([f(int(x)) for x in xs],dtype=np.int64)
        low=np.outer(col(X,lambda x:L(x,r)),col(Y,lambda y:L(y,t)))
        sizeY=col(Y,lambda y:C(y,t+1))
        starY=col(Y,lambda y:C(y-1,t))
        for i in range(r+1):
            low+=np.maximum(np.outer(col(X,lambda x:C(x-1,i-1)),sizeY),
                            np.outer(col(X,lambda x:C(x,i)),starY))
        feasible=(a[:,None]>=max(2,r))&(a[None,:]>=max(2,t))
        low=np.where(feasible,low,0)
        out=np.maximum(out,np.maximum(low,low.T))
    return out

@cache
def selfcaps(d):
    z=np.arange(1<<d,dtype=np.int32)
    count=np.zeros(len(z),dtype=np.int16)
    peak=count.copy()
    for j in range(1,d+1):
        count+=(z>>(j-1))&1
        np.maximum(peak,2*count-j,out=peak)
    s=d//2
    return {(a,b):int(np.count_nonzero((peak>=2*a)&(peak>=2*count+2*b-d)))
            for a in range(s) for b in range(s-a)}

def build(work,limit=83):
    work=Path(work)
    U={}
    allarrays={}
    for s in range(9):
        d=2*s+1
        m=limit+8-s
        B=np.array([[scalarB(d,p,q) for q in range(m+1)] for p in range(m+1)],
                   dtype=np.int64)
        S=singles(s,m,B)
        raw=np.array([[min(1<<60,analytic(d,p,q)) for q in range(m+1)]
                      for p in range(m+1)],dtype=np.int64)
        H=np.zeros((s+1,s+1),dtype=np.int64)
        for (a,b),h in selfcaps(d).items():
            layer=K(d,2*max(a,b)) if min(a,b)==0 else int(U[s-a-b][2*a,2*b])
            H[a,b]=min(h,layer)
        T=np.array([[C(x,k) for k in range(s+1)] for x in range(m+1)],
                   dtype=np.int64)
        F={}
        boxes={}
        # D_{uv}(x,y)=sum C(x,a-u)C(y,b-v) C_ab. Pascal gives
        # D_uv(x,y)=D_uv(x-1,y)+D_{u+1,v}(x-1,y), and likewise in y.
        # Thus a tree of split choices is an exact integer LP dual:
        # leaves use slice rows, independently proved analytic bounds, or
        # layer boxes. This optimizes over ALL adaptive split trees.
        for k in range(s,-1,-1):
            for u in range(k+1):
                v=k-u
                nx,ny=m-u+1,m-v+1
                box=(T[:nx,:s+1-u] @ H[u:,v:] @ T[:ny,:s+1-v].T)
                boxes[u,v]=box
                if k==s and k>0:
                    assert not box.any()
                    F[u,v]=box
                    continue
                if k:
                    rhs=U[s-k][2*u:2*u+nx,2*v:2*v+ny]
                    assert rhs.shape==box.shape
                else:
                    # Independent theorem bound, never a current-instance
                    # product conjecture or a recursively assumed LP result.
                    rhs=raw
                tab=np.minimum(box,rhs)
                if s:
                    left=F[u+1,v]
                    right=F[u,v+1]
                    for x in range(nx):
                        if x:
                            tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                        # All horizontal splits on this row in one prefix min.
                        dist=np.concatenate(([0],np.cumsum(right[x],dtype=np.int64)))
                        tab[x]=dist+np.minimum.accumulate(tab[x]-dist)
                assert np.all(tab>=0)
                F[u,v]=tab
        Z=F[0,0]
        M=np.minimum(raw,np.maximum(S,Z))
        assert np.array_equal(M,M.T) and np.array_equal(Z,Z.T)
        assert np.all(M>=B)
        U[s]=M
        for tag,array in (("M",M),("B",B),("Z",Z),("H",H),
                          ("box",boxes[0,0]),("S",S)):
            allarrays[f"{tag}{s}"]=array
        domain=np.triu(np.ones(B.shape,dtype=bool))
        domain[:2]=False
        before=domain & (boxes[0,0]>B)
        after=domain & (Z>B)
        print("d",d,"q limit",m,"single U>B",int(np.count_nonzero(domain&(S>B))),
              "zero box survivors",int(before.sum()),"adaptive tree survivors",
              int(after.sum()),"all-branch survivors",int((domain&(M>B)).sum()),
              flush=True)
        if s==8:
            survivors=[(p,q) for q in range(2,m+1) for p in range(2,q+1)
                       if M[p,q]>B[p,q]]
            cleared=[(p,q) for q in range(2,m+1) for p in range(2,q+1)
                     if before[p,q] and M[p,q]<=B[p,q]]
            print("Target zero box, adaptive upper, B:",
                  int(boxes[0,0][4,4]),int(Z[4,4]),int(B[4,4]))
            print("New zero-box exclusions (first 20):",cleared[:20])
            print("Residual by q:",
                  [(q,sum(y==q for x,y in survivors)) for q in range(2,m+1)
                   if any(y==q for x,y in survivors)])
            (work/"tree-live.json").write_text(json.dumps(survivors))
            (work/"tree-cleared.json").write_text(json.dumps(cleared))
            for (u,v),tab in F.items():
                allarrays[f"tree{u}_{v}"]=tab
    np.savez_compressed(work/"integer-dual-dp.npz",**allarrays)
    print("Replay: import pascal; pascal.build(directory); archive",str(work),flush=True)
'''
(work/"pascal.py").write_text(source)
sys.path.insert(0,str(work))
import pascal
pascal.build(work)
```
