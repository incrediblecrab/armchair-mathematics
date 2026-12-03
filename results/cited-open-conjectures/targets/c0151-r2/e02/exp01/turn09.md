```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
from fractions import Fraction
import numpy as np

# Exhaust all extension edges AND all positive integer bag sizes in two
# finite domains. Use symmetry only on templates; enumerate every ordered
# weight vector on each representative. Bound the maximum, not just hits.
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
pairs = lambda k: list(it.combinations(range(k),2))
tri = [sum(1<<i for i in q) for q in it.combinations(range(7),3)
       if all(core[i,j] for i,j in it.combinations(q,2))]
allowed = [m for m in range(128) if all(m&q!=q for q in tri)]
indep = [not any(core[i,j] and m>>i&1 and m>>j&1 for i,j in pairs(7))
         for m in range(128)]
actions = [[sum(1<<((d*i+a)%7) for i in range(7) if m>>i&1)
            for m in range(128)] for d in (-1,1) for a in range(7)]

def templates(t):
    if t==8:
        labeled = [(m,) for m in allowed]
        canon = lambda z:min((g[z[0]],) for g in actions)
    else:
        labeled = [(a,b,e) for a in allowed for b in allowed for e in (0,1)
                   if not e or indep[a&b]]
        canon = lambda z:min((*sorted((g[z[0]],g[z[1]])),z[2]) for g in actions)
    reps = sorted({canon(z) for z in labeled})
    result = []
    for z in reps:
        A = np.zeros((t,t),dtype=np.int64)
        A[:7,:7] = core
        for j,m in enumerate(z[:t-7],7):
            A[:7,j] = A[j,:7] = [(m>>i)&1 for i in range(7)]
        if t==9:
            A[7,8] = A[8,7] = z[2]
        assert all(sum(A[i,j] for i,j in it.combinations(s,2))<=5
                   for s in it.combinations(range(t),4))
        result.append(A)
    return result,len(labeled)

def coloring(A):
    t = len(A)
    order = sorted(range(t),key=lambda i:-A[i].sum())
    c = [-1]*t
    def visit(h,k):
        if h==t: return True
        i = order[h]
        banned = {c[j] for j in range(t) if A[i,j]}
        for v in range(min(k,max(c)+2)):
            if v not in banned:
                c[i]=v
                if visit(h+1,k): return True
                c[i]=-1
        return False
    for k in range(4,t+1):
        if visit(0,k):
            assert all(c[i]!=c[j] for i,j in pairs(t) if A[i,j])
            return k

def gram(A,w,d,sign):
    v=np.sqrt(w)
    l,U=np.linalg.eigh(v[..., :,None]*A*v[...,None,:])
    return np.rint(d*U*np.sqrt(np.maximum(sign*l,0))[...,None,:]
                   /v[..., :,None]).astype(np.int64)

scale=10**7
def run(t,N):
    graphs,labeled=templates(t)
    lo=hi=Fraction(0)
    hi_precision=unfiltered=after_color=after_shared=0
    def exact(A,w):
        nonlocal lo,hi,hi_precision
        hi_precision+=1
        n=int(w.sum())
        d=32768
        W=w.astype(object)
        W2=W[:,None]*W
        Z=gram(A,w,d,1).astype(object)
        P=Z@Z.T
        L=int((W2*A*P).sum())
        Q=int((W2*P**2).sum())
        lb=Fraction(9*L*L,4*n*n*Q) if L>0 else Fraction(0)
        if L>0 and 9*L*L>4*n*n*Q:
            print("HIT: edges, integer weights, integer Gram rows, L,Q,n:",
                  [(i,j) for i,j in pairs(t) if A[i,j]],w.tolist(),
                  Z.tolist(),L,Q,n,flush=True)
            raise SystemExit
        Y=gram(A,w,d,-1).astype(object)
        H=d*d*A+Y@Y.T
        ub=Fraction(9*int((W2*H**2).sum()),4*n*n*d**4)
        assert lb<=ub
        lo,hi=max(lo,lb),max(hi,ub)

    # Seed with legal points only, to reduce subsequent work. No discarded
    # point may have an upper bound exceeding the incumbent lower bound.
    for A in graphs[::max(1,len(graphs)//12)]:
        for q in it.combinations(range(t),3):
            if all(A[i,j] for i,j in it.combinations(q,2)):
                for shift in range(3):
                    w=np.ones(t,dtype=np.int64)
                    for h,i in enumerate(q):
                        w[i]+=(N-t+(h+shift)%3)//3
                    assert w.sum()==N
                    exact(A,w)
    data=[]
    ix,jx=np.triu_indices(t,1)
    for A in graphs:
        shared=[]
        for q in [()]+[q for q in it.combinations(range(t),3)
                       if all(A[i,j] for i,j in it.combinations(q,2))]:
            w=np.ones(t,dtype=np.int64)
            w[list(q)]=max(1,(N-t+3)//3)
            Y=gram(A,w,32,-1)
            shared.append(9*(32**2*A+Y@Y.T)**2)
        data.append((A,A[ix,jx].astype(np.int32),coloring(A),shared))
    print("begin: types, order cap, labeled extensions, representatives, "
          "positive ordered weights per template:",t,N,labeled,len(data),
          math.comb(N,t),flush=True)

    def cutoffs(cut,d):
        return np.array([4*n*n*d**4*cut//scale for n in range(N+1)],dtype=np.int64)
    gen=it.combinations(range(1,N+1),t)
    while True:
        chunk=list(it.islice(gen,4096))
        if not chunk: break
        bars=np.array(chunk,dtype=np.int32)
        W=bars.copy()
        W[:,1:]-=bars[:,:-1]
        ns=bars[:,-1].astype(np.int64)
        ww=W[:,ix]*W[:,jx]
        for A,ev,k,shared in data:
            unfiltered+=len(W)
            cut=int(lo*scale)
            # Ando-Lin: s+ <= (1-1/k)*2m. Strict integer comparison.
            ids=np.flatnonzero(18*scale*(k-1)*(ww@ev).astype(np.int64)
                               >4*cut*k*ns**2)
            after_color+=len(ids)
            if not len(ids): continue
            lim=cutoffs(cut,32)
            for H in shared:
                X=W[ids].astype(np.int64)
                z=((X@H)*X).sum(axis=1)
                ids=ids[z>lim[ns[ids]]]
                if not len(ids): break
            after_shared+=len(ids)
            if not len(ids): continue
            # Integer Gram check for each surviving point. Floating
            # factorization only proposes Y; rejection uses its exact norm.
            lim=cutoffs(cut,256)
            for off in range(0,len(ids),256):
                j=ids[off:off+256]
                X=W[j].astype(np.int64)
                Y=gram(A,X,256,-1)
                H=256**2*A+Y@Y.swapaxes(1,2)
                assert 9*N*N*int(abs(H).max())**2 < 2**63
                z=9*((X[:, :,None]*X[:,None,:])*(H**2)).sum(axis=(1,2))
                for w in X[z>lim[ns[j]]]:
                    exact(A,w)
    assert unfiltered==len(data)*math.comb(N,t)
    print("complete: t, all orders, labeled graph/weight pairs before symmetry, "
          "pairs after symmetry, surviving color, surviving shared Gram, "
          "high-precision checks including seeds:",
          t,(t,N),labeled*math.comb(N,t),unfiltered,after_color,after_shared,
          hi_precision,flush=True)
    print("certified exhaustive maximum of R=9s+/(4n^2) in units 1e-7:",
          int(lo*scale),-((-hi*scale)//1),flush=True)

run(8,26)
run(9,20)
```
