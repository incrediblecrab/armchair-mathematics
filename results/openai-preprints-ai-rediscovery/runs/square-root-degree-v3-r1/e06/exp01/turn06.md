```python
from math import comb, isqrt, lcm
from functools import lru_cache
from collections import Counter
from time import monotonic
from contextlib import nullcontext
import numpy as np
from sympy import Matrix
from scipy.optimize import linprog
from scipy.linalg import qr

# Extend the modular-lift LP to weighted ideals and certify CLOSED intervals,
# not just individual rational ratios. Block p has weight t, block q weight 1.
# axis[n] is the least degree of a symmetric slice with nonzero gain
# (the meet-in-the-middle forward-difference test from the previous runs).
axis = [0,1,2,3,4,5,6,7,7,9,10,11,12,13,13,15,16,17,18,19,19,21,22,23]
stats = Counter()

@lru_cache(None)
def alphabet(p):
    u = (np.arange(2**(p+1),dtype=np.int64)[:,None] >> np.arange(p+1)) & 1
    D = np.stack([np.diff(u,n=i,axis=1)[:,0] for i in range(p+1)],axis=1)
    return u,D

@lru_cache(None)
def gap_factors(g):
    return tuple((r,max(r**e for e in range(1,g.bit_length()+1) if g%r**e==0))
                 for r in range(2,g+1)
                 if g%r==0 and all(r%h for h in range(2,isqrt(r)+1)))

@lru_cache(None)
def lifts(p,key):
    if not key:
        return ()
    u,D = alphabet(p)
    sig = np.concatenate([D[:,i:]%r for r,i in key],axis=1)
    _,rep,cls = np.unique(sig,axis=0,return_index=True,return_inverse=True)
    z = u-u[rep[cls.reshape(-1)]]
    z = z[np.any(z!=0,axis=1)]
    if not len(z):
        return tuple(map(tuple,np.eye(p+1,dtype=np.int64)))
    _,R,piv = qr(z.T.astype(float),mode='economic',pivoting=True)
    rank = int(np.count_nonzero(abs(np.diag(R))>1.e-7))
    if rank==p+1:
        return ()
    out = []
    for v in Matrix(z[piv[:rank]].tolist()).nullspace():
        den = lcm(*(int(x.q) for x in v))
        h = tuple(int(x*den) for x in v)
        if sum(map(abs,h))<2**62 and not np.any(z@np.array(h,dtype=np.int64)):
            out.append(h)
    return tuple(out)

@lru_cache(None)
def wal(n,i):
    return [sum((-1)**h*comb(i,h)*comb(n-i,k-h)
                for h in range(max(0,k-n+i),min(i,k)+1)) for k in range(n+1)]

@lru_cache(None)
def data(p,q):
    wp = np.array([comb(p,l) for l in range(p+1)],dtype=np.int64)
    wq = np.array([comb(q,k) for k in range(q+1)],dtype=np.int64)
    b = np.outer(wp*(p-2*np.arange(p+1)),wq).ravel()
    a = np.outer(wp,wq*(q-2*np.arange(q+1))).ravel()
    W = np.array([np.outer(wal(p,i),wal(q,j)).ravel()
                  for j in range(q+1) for i in range(p+1)])
    return a,b,W

@lru_cache(maxsize=40)
def constraints(p,q,cut):
    # cut[j] is the first forbidden i at large level j; p+1 means none.
    _,_,W = data(p,q)
    C = [W[j*(p+1)+i] for j in range(q+1) for i in range(cut[j],p+1)]
    reverse = tuple(sum(i<k for k in cut) for i in range(p+1))
    for P,Q,first,trans in [(p,q,cut,False),(q,p,reverse,True)]:
        if P>12:
            continue
        for g in range(2,Q+1):
            key = tuple((r,first[s]) for r,s in gap_factors(g) if first[s]<=P)
            for h in lifts(P,key):
                for k in range(Q+1-g):
                    v = np.zeros((P+1,Q+1),dtype=np.int64)
                    v[:,k]=h
                    v[:,k+g]=-v[:,k]
                    C.append((v.T if trans else v).ravel())
    if not C:
        return None
    C = np.stack(C)
    scale = np.max(abs(C),axis=1)
    _,R,piv = qr((C/scale[:,None]).T,mode='economic',pivoting=True)
    piv = piv[:int(np.count_nonzero(abs(np.diag(R))>1.e-8))]
    C,scale = C[piv],scale[piv]
    return C.astype(object),C/scale[:,None],scale

@lru_cache(maxsize=8000)
def bound(p,q,cut,hi,den):
    a,b,_ = data(p,q)
    c = den*a+hi*b
    box = int(abs(c).sum())
    sys = constraints(p,q,cut)
    if sys is None:
        return box
    C,E,scale = sys
    H = int(max(abs(c)))
    opt = linprog(-c/H,A_eq=E,b_eq=np.zeros(len(E)),bounds=(-1,1),method='highs')
    stats['LP']+=1
    if not opt.success:
        stats['LP failures']+=1
        return box
    D = 2**32
    y = np.array([round(-v*H*D/int(s)) for v,s in zip(opt.eqlin.marginals,scale)],
                 dtype=object)
    # c.f is integral at the rational upper endpoint in this scaling.
    return min(box,sum(abs(int(z)) for z in c.astype(object)*D-y@C)//D)

def ruled_out(p,q,lo,hi,den):
    a,b,_ = data(p,q)
    H = int(abs(den*a+hi*b).sum())
    N2 = 4**(p+q)
    floor2 = N2*max(axis(p)*lo*lo,axis(q)*den*den) if callable(axis) else \
             N2*max(axis[p]*lo*lo,axis[q]*den*den)
    old = None
    while H*H>floor2:
        # A strict hit with aligned nonnegative gains must have M(lo)<H^2
        # in integer scaling; thus every mask meeting or exceeding H^2 is zero.
        cut = []
        for j in range(q+1):
            v = H*H-N2*j*den*den
            cut.append(0 if v<=0 else min(p+1,(v+N2*lo*lo-1)//(N2*lo*lo))
                       if lo else p+1)
        cut = tuple(cut)
        if old==cut:
            return False
        old = cut
        H = min(H,bound(p,q,cut,hi,den))
    return True

def cover(p,q,den=128):
    left = []
    def visit(lo,hi):
        if ruled_out(p,q,lo,hi,den):
            stats['interval certificates']+=1
        elif hi-lo==1:
            if left and left[-1][1]==lo:
                left[-1]=(left[-1][0],hi)
            else:
                left.append((lo,hi))
        else:
            mid=(lo+hi)//2
            visit(lo,mid)
            visit(mid,hi)
    visit(0,den)
    return left

try:
    from threadpoolctl import threadpool_limits
    guard=threadpool_limits(limits=1)
except ImportError:
    guard=nullcontext()

start=monotonic()
with guard:
    for n in range(12,25):
        for p in [3]+list(range(5,n//2+1)):
            q=n-p
            left=cover(p,q)
            right=cover(q,p) if p!=q else left
            print((p,q),"unresolved /128:",left,"reciprocal:",right,
                  "LPs",stats['LP'],flush=True)
            if monotonic()-start>260:
                break
        else:
            continue
        break
print(dict(stats),flush=True)
```
