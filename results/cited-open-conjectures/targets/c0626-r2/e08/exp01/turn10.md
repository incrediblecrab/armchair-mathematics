```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

# For a rank-five residual simplex, the ten-sum layer has exactly as many
# points as bounded count vectors: no two such vectors agree mod 5.
# It lies in a LINEAR five-space H because 10=0 mod 5. Bound the exact
# number of missed full-pair targets in H, simultaneously over all H.
def match(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
iv=np.array([0,1,3,2,4],dtype=np.int16)
V=np.array(list(product(range(5),repeat=7)),dtype=np.int16)
w=5**np.arange(6,-1,-1,dtype=np.int32)
piv=V[np.arange(len(V)),np.argmax(V!=0,axis=1)]
canon=((V*iv[piv,None])%5)@w
dirs=np.flatnonzero(canon==np.arange(len(V)))[1:]
Q=V[dirs]
Qindex=np.full(len(V),-1,dtype=np.int32)
Qindex[dirs]=np.arange(len(dirs))
vec=np.array([v for v in product(range(5),repeat=5)
              if any(v) and next(t for t in v if t)==1],dtype=np.int16)
coeff=np.array(list(product(range(5),repeat=2))[1:],dtype=np.int16)

def core_classes():
    T=np.array(list(product(range(5),repeat=3)),dtype=np.int16)
    base=(0,25,5,1)
    todo=set(combinations(sorted(set(range(125))-set(base)),2))
    order=np.array(list(permutations(range(6))))
    small=np.array([v for v in product(range(5),repeat=6) if sum(v)==5],dtype=np.int16)
    while todo:
        pair=min(todo); A=T[list(base+pair)]
        B=A[order]-A[order[:,0],None]
        a,b,c=(B[:,i] for i in (1,2,3))
        adj=np.stack([np.cross(b,c),np.cross(c,a),np.cross(a,b)],axis=2)
        det=(a*adj[:,:,0]).sum(axis=1)%5; ok=det!=0
        z=(((B[ok,4:,:]@adj[ok])%5)*iv[det[ok],None,None])%5
        orb=set(map(tuple,np.sort(z@np.array([25,5,1]),axis=1).tolist()))
        assert pair in orb and orb<=todo
        todo-=orb
        if not ((small@A%5)==0).all(axis=1).any():
            yield np.pad(A[-2:],((0,0),(4,0)))

def full_rel(X):
    G=np.column_stack(((X.sum(axis=1)-1)%5,-X,np.eye(2,dtype=np.int16)))%5
    return coeff@G%5

def bad_set(X):
    F=np.vstack((np.zeros((1,7),dtype=np.int16),np.eye(7,dtype=np.int16),X))
    rel=full_rel(X)
    assert not (rel.sum(axis=1)==5).any()
    ok=~((rel[:,M[:,:,0]]+rel[:,M[:,:,1]])%5==0).all(axis=2).any(axis=0)
    E=(F[M[ok,:,0]]-F[M[ok,:,1]])%5
    hit=np.zeros(len(V),dtype=bool)
    for k in range(0,len(E),80):
        a=((vec@E[k:k+80])%5)@w
        hit[canon[a]]=True
    hit[0]=True
    W=((V[~hit[canon]]-2*F.sum(axis=0))%5)@w
    return W

def hyper_counts(W):
    a=np.zeros((len(V),5),dtype=np.int32)
    a[W,0]=1
    a=a.reshape((5,)*8)
    for j in range(7):
        a=np.moveaxis(a,j,0)
        b=np.empty_like(a)
        for t in range(5):
            b[t]=sum(np.roll(a[i],t*i,axis=-1) for i in range(5))
        a=np.moveaxis(b,0,j)
    a=a.reshape(-1,5)
    assert a[0,0]==len(W) and (a.sum(axis=1)==len(W)).all()
    return a[dirs,0]

limits=(413,469,506,546)
def flat_screen(W):
    # For the 6 projective forms on a dual line, sum h_i = |W|+5|W cap H|.
    # Enumerate just the two highest-weight directions on any qualifying
    # line, breaking ties by index. No floating point or heuristic pruning.
    h=hyper_counts(W)
    order=np.argsort(-h,kind='stable')
    rank=np.empty(len(Q),dtype=np.int32); rank[order]=np.arange(len(Q))
    hs=h[order]
    cutoff=len(W)+5*min(limits)
    coarse=(int(hs[:6].sum())-len(W))//5
    hist=Counter()
    for i in range(len(order)-1):
        a=int(hs[i])
        if 6*a<cutoff:break
        end=np.searchsorted(-hs,-((cutoff-a+4)//5),side='right')
        if end<=i+1:continue
        js=order[i+1:end]
        for k in range(0,len(js),1024):
            j=js[k:k+1024]
            u=Q[order[i]]+np.arange(1,5,dtype=np.int16)[:,None,None]*Q[j]
            z=Qindex[canon[(u%5)@w]]
            assert (z>=0).all()
            ok=(rank[z]>rank[j]).all(axis=0)
            sums=a+h[j[ok]]+h[z[:,ok]].sum(axis=0)-len(W)
            assert not (sums%5).any()
            hist.update((sums[sums>=5*min(limits)]//5).tolist())
    return coarse,hist

rng=np.random.default_rng(591317)
families={'all four-tip core orbits':list(core_classes())}
assert len(families['all four-tip core orbits'])==19
for tips in (0,1,2,3):
    fam=[]
    while len(fam)<10:
        X=np.zeros((2,7),dtype=np.int16)
        X[:,tips:]=rng.integers(0,5,(2,7-tips))
        if (full_rel(X).sum(axis=1)==5).any():continue
        fam.append(X)
    families['sample, forced tips '+str(tips)]=fam
for name,family in families.items():
    fail=np.zeros(len(limits),dtype=int); totals=np.zeros_like(fail)
    worst=None
    for X in family:
        W=bad_set(X)
        coarse,hist=flat_screen(W)
        n=np.array([sum(v for m,v in hist.items() if m>=t) for t in limits])
        fail+=n>0; totals+=n
        outcome=(max(hist,default=0),coarse,len(W),X.tolist(),sorted(hist.items())[-5:])
        if worst is None or outcome[:2]>worst[:2]:worst=outcome
    print(name,"full supports",len(family),"simplex layer sizes",limits,
          "not excluded by cardinality",fail.tolist(),"heavy flat counts",totals.tolist(),
          "worst (max >=413 or 0, coarse upper bound, total holes, extra sites, histogram tail)",
          worst,flush=True)
```
