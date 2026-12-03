```python
from math import comb, isqrt, lcm
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from sympy import Matrix

# Equal-weight slice of the two-block search. Split by the ACTUAL degree d.
# In addition to forbidden Walsh equations, transfer modular information
# back to characteristic zero using the complete alphabet of Boolean rows.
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
    delta=np.stack([np.diff(u,n=i,axis=1)[:,0] for i in range(p+1)],axis=1)
    return u,delta

def restrictions(p,gap,d):
    # For rows k,k+gap and s=r^a | gap, all small-axis differences
    # of order >= d-s+1 coincide mod r, by (1+Delta)^s = 1+Delta^s.
    out=[]
    for r in range(2,gap+1):
        if gap%r or any(r%v==0 for v in range(2,isqrt(r)+1)):
            continue
        s=r
        while gap%(s*r)==0:
            s*=r
        i=max(0,d-s+1)
        if i<=p:
            out.append((r,i))
    return tuple(out)

@lru_cache(None)
def lifts(p,restr):
    if not restr:
        return ()
    u,D=rows(p)
    sig=np.concatenate([D[:,i:]%r for r,i in restr],axis=1)
    _,idx,inv=np.unique(sig,axis=0,return_index=True,return_inverse=True)
    # Differences to representatives span differences of ALL compatible pairs.
    z=u-u[idx[inv.reshape(-1)]]
    z=z[np.any(z!=0,axis=1)]
    if not len(z):
        return tuple(tuple(int(i==j) for i in range(p+1)) for j in range(p+1))
    # Floating pivot selection is only a heuristic; verify every lifted
    # identity against every class member with exact integers afterwards.
    _,R,piv=qr(z.T.astype(float),mode='economic',pivoting=True)
    rank=int(np.count_nonzero(abs(np.diag(R))>1.e-7))
    if rank==p+1:
        return ()
    out=[]
    for v in Matrix(z[piv[:rank]].tolist()).nullspace():
        den=lcm(*(int(x.q) for x in v))
        h=tuple(int(x*den) for x in v)
        if sum(map(abs,h))<2**62 and not np.any(z@np.array(h,dtype=np.int64)):
            out.append(h)
    return tuple(out)

@lru_cache(None)
def wal(n,i):
    return [sum((-1)**h*comb(i,h)*comb(n-i,k-h)
                for h in range(max(0,k-n+i),min(i,k)+1)) for k in range(n+1)]

def constraints(p,q,d):
    eq=[]
    for i in range(p+1):
        for j in range(q+1):
            if i+j>d:
                eq.append(np.outer(wal(p,i),wal(q,j)).ravel())
    orig=len(eq)
    for P,Q,trans in [(p,q,False),(q,p,True)]:
        if P>12:
            continue
        for s in range(1,Q+1):
            for h in lifts(P,restrictions(P,s,d)):
                for k in range(Q+1-s):
                    z=np.zeros((P+1,Q+1),dtype=np.int64)
                    z[:,k]=h
                    z[:,k+s]=-z[:,k]
                    eq.append((z.T if trans else z).ravel())
    C=np.stack(eq)
    # Only retain a numerically independent subset. Discarding any genuine
    # equations weakens the bound but never invalidates it.
    scale=np.max(abs(C),axis=1)
    _,R,piv=qr((C/scale[:,None]).T,mode='economic',pivoting=True)
    rank=int(np.count_nonzero(abs(np.diag(R))>1.e-8))
    return C[piv[:rank]],orig

def solve(p,q,d):
    C,orig=constraints(p,q,d)
    scale=np.max(abs(C),axis=1)
    c=np.array([comb(p,l)*comb(q,k)*(p+q-2*k-2*l)
                for l in range(p+1) for k in range(q+1)],dtype=np.int64)
    H=max(abs(c))
    opt=linprog(-c/H,A_eq=C/scale[:,None],b_eq=np.zeros(len(C)),
                bounds=(-1,1),method='highs')
    if not opt.success:
        return False,len(C)-orig,None
    # For every real dual vector y, c.f <= ||c-yC||_1 since Cf=0.
    # Round y to dyadic rationals and evaluate this certificate in integers.
    den=2**32
    y=[round(-a*int(H)*den/int(s)) for a,s in zip(opt.eqlin.marginals,scale)]
    residual=c.astype(object)*den-np.array(y,dtype=object)@C.astype(object)
    num=sum(abs(int(z)) for z in residual)
    N=2**(p+q)
    return num*num<=d*(N*den)**2,len(C)-orig,round(num/(N*den),6)

# Bound BLAS threads: these dense row systems have at most 169 columns.
from contextlib import nullcontext
try:
    from threadpoolctl import threadpool_limits
    guard=threadpool_limits(limits=1)
except ImportError:
    guard=nullcontext()

start=monotonic()
with guard:
    for n in range(12,25):
        N=2**n
        G=sum(comb(n,k)*abs(n-2*k) for k in range(n+1))
        dmax=(G*G-1)//(N*N)
        for p in range(5,n//2+1):
            q=n-p
            proven=[]; left=[]
            for d in range(max(axis(p),axis(q)),dmax+1):
                ok,lift,bound=solve(p,q,d)
                (proven if ok else left).append((d,lift,bound))
            print((p,q),"certified (degree,extra rank,upper):",proven,
                  "unresolved:",left,flush=True)
            if monotonic()-start>260:
                print("time budget",flush=True)
                break
        else:
            continue
        break
```
