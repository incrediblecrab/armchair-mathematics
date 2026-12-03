```python
import itertools as it, time, math
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Give all six edges unit length, even when they cannot simultaneously
# attain it. For midpoint axes the three squared lengths have pairwise
# sums <= 1. Thus it suffices to investigate (t,1-t,1-t), 1/2 <= t <= 1.
# Use the order-eight group preserving the distinguished edge matching.
perms=list(it.permutations(range(4)))
G=[g for g in perms if set(g[:2]) in ({0,1},{2,3})]
E=list(it.combinations(range(4),2)); D=48
F={}
for s in (1,2,3):
    reps={}
    for q in it.combinations(range(1,D),4):
        if sum(q)!=s*D: continue
        a=[2*(q[i]+q[j]) for i,j in E]
        if all(z%D for z in a): reps[tuple(z//D for z in a)]=q
    assert len(reps)==(4 if s==2 else 2)
    F[s]=np.array([p for q in reps.values() for p in it.permutations(q)])
def model(n):
    rows=[]
    for s in (1,2,3):
        for a,b,c in it.product(range(n-s+1),repeat=3):
            d=n-s-a-b-c
            if min(d,a-b,c-d,a-c)<0: continue
            X=F[s]+D*np.array([a,b,c,d])
            X=X[(X[:,0]>X[:,1])&(X[:,2]>X[:,3])&(X[:,0]>X[:,2])]
            if len(X): rows.append(X)
    X=np.vstack(rows)
    def key(typ,g):
        a,b,c,d=(X[:,i] for i in g)
        u,v=(c,d) if typ==0 else (a-b,c-d)
        i,f=np.divmod(u,D); j,h=np.divmod(v,D)
        k=2*(2*(f+h)//D)+(f>h) if typ==0 else 2*(f>h)+(f+h>D)
        return ((i+n)*(2*n+1)+j+n)*8+k
    cols=[]; w=[]; types=[]
    for typ,t,lbl in [(0,(0,1,2,3),0),(0,(0,2,1,3),0),
                      (1,(0,1,2,3),1),(1,(0,2,1,3),2)]:
        group={}
        for h in G:
            g=tuple(h[i] for i in t)
            x,y=sorted(g[:2]),sorted(g[2:])
            ax=tuple(x) if not typ else min(tuple(x),tuple(y))
            group.setdefault(ax,[]).append(g)
        pairs=[]; entries=[]
        for gs in group.values():
            ks=np.array([key(typ,g) for g in gs]); can=ks.min(axis=0)
            entries.append(can)
            for k in ks: pairs.append(np.unique((k.astype('int64')<<32)+can))
        z=np.unique(np.concatenate(pairs))
        raw=z>>32; canon=z%(1<<32)
        assert len(np.unique(raw))==len(raw)
        labels,ix=np.unique(canon,return_inverse=True)
        a=np.bincount(ix,weights=1+2*((typ==0)&np.isin(raw%8//2,[1,2])))*len(group)
        assert sum(a)==8*n*n*len(group)
        cols.extend(len(w)+np.searchsorted(labels,k) for k in entries)
        w.extend(a); types.extend([lbl]*len(a))
    inc=np.unique(np.sort(np.stack(cols,axis=1),axis=1),axis=0)
    A=sparse.coo_matrix((np.ones(inc.size),(np.repeat(np.arange(len(inc)),9),inc.ravel())),
                        shape=(len(inc),len(w))).tocsr()
    return A,np.array(w),np.array(types)

def frontier(g,n,Q):
    # Minimum dual capacity multiplier on distinguished midpoint tiles
    # at prescribed other-midpoint multiplier Q. Edge capacities fixed.
    A,w,typ=g; m=A.shape[0]
    B=sparse.hstack([A.T,(-w*(typ==1))[:,None]],format='csr')
    r=linprog(np.r_[np.zeros(m),1.],A_ub=B,b_ub=w*np.choose(typ,[1,0,Q]),
        A_eq=sparse.csr_matrix(np.r_[np.ones(m),0][None,:]),b_eq=[4*n*n],
        bounds=(0,None),method='highs')
    return r.fun if r.success else math.inf
st=time.monotonic()
for n in (4,6,8,10,12,16,20):
    g=model(n)
    print("mesh",n,g[0].shape,flush=True)
    # A rectangle works on [lo,hi] if f(1/sqrt(1-lo)) <= 1/sqrt(hi).
    lo=.5
    for j in range(16):
        Q=1/math.sqrt(1-lo)
        f=frontier(g,n,Q)
        hi=min(1.,1/(max(f,1e-10)**2))
        print("  lo %.8f Q %.8f f %.10f certified to (floating) %.8f"%(lo,Q,f,hi),flush=True)
        if hi>=1-1e-9 or hi-lo<1e-6: break
        lo=hi-1e-9
    print("seconds",round(time.monotonic()-st,1),flush=True)
    if time.monotonic()-st>170: break
```
