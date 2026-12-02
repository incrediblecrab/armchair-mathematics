```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, gcd
from random import Random
from time import monotonic
import numpy as np
import networkx as nx
from scipy.spatial import ConvexHull, QhullError

rng = Random(328602)
t0 = monotonic()
I = np.int64

@lru_cache(None)
def subsets(d,k):
    return np.array(list(combinations(range(d),k)),dtype=I)

def seed(d):
    blocks=[]
    while d:
        k=rng.choice([x for x in (1,2,2,2,3,4,4,6) if x<=d])
        U=np.eye(k,dtype=I)
        if k==2:
            cyc=np.array([(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)],dtype=I)
            R=cyc[rng.choice([[0,2,4],[0,2,3,5],[0,1,2,4],[0,1,2,3,4],list(range(6))])]
        elif k in (4,6) and rng.random()<0.8:
            R=np.vstack((U,-U,-np.ones((1,k),dtype=I)))
            if rng.randrange(2): R=np.vstack((R,np.ones((1,k),dtype=I)))
        else:
            R=np.vstack((U,-np.ones((1,k),dtype=I)))
        blocks.append(R)
        d-=k
    rng.shuffle(blocks)
    A=np.empty((0,0),dtype=I)
    for R in blocks:
        n,b=A.shape
        m,k=R.shape
        twist=np.zeros((m,b),dtype=I)
        if n and m==k+1:
            for _ in range(rng.randrange(k+1)):
                twist[-1]+=A[rng.randrange(n)]
        A=np.vstack((np.pad(A,((0,0),(0,k))),np.hstack((twist,R))))
    return A

def certify(A):
    n,d=A.shape
    if n<=d or n>3*d or np.abs(A).max()>5 or len(set(map(tuple,A.tolist())))!=n: return
    try: q=ConvexHull(A)
    except QhullError: return
    if len(q.vertices)!=n or np.max(q.equations[:,-1])>=0: return
    H=np.rint(q.equations[:,:d]/(-q.equations[:,d:d+1]))
    if np.max(np.abs(H))>10000: return
    H=H.astype(I)
    F=q.simplices.astype(I)
    Z=H@A.T
    if Z.max()!=1 or np.any((Z==1).sum(axis=1)!=d) or not np.all(np.take_along_axis(Z,F,axis=1)==1): return
    # Certify completeness independently of floating hull enumeration.
    # Each proposed facet is supporting, and the proposed set is closed across ridges.
    b=(1<<F)
    keys=b.sum(axis=1)
    if len(np.unique(keys))!=len(F): return
    if not np.all(np.unique((keys[:,None]-b).ravel(),return_counts=True)[1]==2): return
    X=A[F]
    B=np.rint(np.linalg.inv(X.astype(float)))
    if np.max(np.abs(B))>10**6: return
    if not np.all(X@B.astype(I)==np.eye(d,dtype=I)): return
    return F,H,Z

def invariants(F,d):
    bits=1<<F
    counts=[1]+[len(np.unique(bits[:,subsets(d,k)].sum(axis=2))) for k in range(1,d+1)]
    h=tuple(sum((-1)**(j-i)*comb(d-i,j-i)*counts[i] for i in range(j+1)) for j in range(d+1))
    assert h==h[::-1]
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*x for i,x in enumerate(g)))
    return h,tuple(g)

def det(X):
    a=[list(map(int,r)) for r in X]
    s=p=1
    for j in range(len(a)-1):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None: return 0
        if i!=j: a[i],a[j]=a[j],a[i]; s=-s
        q=a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                num=q*a[i][k]-a[i][j]*a[j][k]
                assert num%p==0
                a[i][k]=num//p
        p=q
    return s*a[-1][-1]

def obstruction(A,F):
    n,d=A.shape
    A=np.vstack((A,np.zeros((1,d),dtype=I)))
    edges={tuple(sorted(e)) for f in F.tolist() for e in combinations(f,2)}
    groups=defaultdict(list)
    for i,j in combinations_with_replacement(range(n+1),2):
        groups[tuple(A[i]+A[j])].append((i,j))
    G=nx.empty_graph(n+1)
    for pairs in groups.values():
        fixed=pairs if len(pairs)==1 else [(i,j) for i,j in pairs if i==j or (i,j) in edges]
        if len(fixed)>1: return "pair conflict",fixed
        if fixed and fixed[0][0]!=fixed[0][1]: G.add_edge(*fixed[0])
    central=[set(f)|{n} for f in F.tolist()]
    for K in nx.find_cliques(G):
        if len(K)>d+1: return "oversized",K
        if any(set(K)<=f for f in central): continue
        X=A[K[1:]]-A[K[0]]
        v=0
        for J in combinations(range(d),len(X)):
            v=gcd(v,abs(det(X[:,J])))
            if v==1: break
        if v!=1: return ("dependent" if v==0 else "nonprimitive"),(K,v)
    return "SURVIVOR",None

def proposal(A,F,H):
    n,d=A.shape
    mode=rng.randrange(12)
    if mode<3:
        return np.delete(A,rng.randrange(n),axis=0)
    if mode<6:
        # Convex-hull additions are not restricted to smooth blow-ups.
        l=rng.choice((2,2,3,4))
        J=subsets(d,l)
        S=(A[F[rng.randrange(len(F))]][J]).sum(axis=1)
        Z=S@H.T
        idx=np.flatnonzero(~(Z==1).any(axis=1) & (Z>1).any(axis=1))
        if not len(idx): return
        return np.vstack((A,S[rng.choice(idx.tolist())]))
    if mode<9:
        i,j=rng.sample(range(n),2)
        B=A.copy()
        B[i]+=rng.choice((-1,1))*A[j]
        return B
    if mode==9:
        i,j,k=rng.sample(range(n),3)
        B=A.copy()
        B[i]=A[j]+A[k]
        return B
    # Integral piecewise-linear shear; recompute the hull and certify it anew.
    f=F[rng.randrange(len(F))]
    if rng.randrange(2):
        ell=np.eye(d,dtype=I)[rng.randrange(d)]
    else:
        ell=np.rint(np.linalg.inv(A[f].astype(float))).astype(I)[:,rng.randrange(d)]
    ell=ell*rng.choice((-1,1))
    levels=A@ell
    ker=np.flatnonzero(levels==0)
    if not len(ker) or levels.max()<=0 or levels.min()>=0: return
    u=A[rng.choice(ker.tolist())]*rng.choice((-1,1))
    return A+np.maximum(0,levels)[:,None]*u

def label(A):
    return tuple(sorted(bytes(np.asarray(row,dtype=np.int8)) for row in A))

profiles=set(); attempted=set(); pool=[]; stats=Counter(); batch=Counter()
freq=Counter(); obs_examples={}; survivors=[]; npass=trials=0
while monotonic()-t0<235 and npass<2048 and trials<120000:
    trials+=1
    if not pool or rng.random()<0.075:
        A=seed(rng.choice((6,7)))
    else:
        A,F,H=rng.choice(pool)
        A=proposal(A,F,H)
        if A is None: continue
    key=label(A)
    if key in attempted: continue
    attempted.add(key)
    cert=certify(A)
    if cert is None: continue
    F,H,Z=cert
    n,d=A.shape
    profile=(d,tuple(sorted(x.tobytes() for x in np.sort(Z,axis=0).T.astype(np.int16))))
    if profile in profiles: continue
    profiles.add(profile)
    if len(pool)<1000: pool.append((A,F,H))
    elif rng.random()<0.7: pool[rng.randrange(len(pool))]=(A,F,H)
    if n<=2*d: continue
    h,g=invariants(F,d)
    state,w=obstruction(A,F) if min(g)<0 else ("nonnegative",None)
    npass+=1; stats[d,state]+=1; batch[state]+=1
    if min(g)<0: freq[d,g]+=1
    if state=="SURVIVOR":
        survivors.append((A.tolist(),h,g))
        print("LIFT SEARCH INPUT",survivors[-1],flush=True)
        if len(survivors)>=3: break
    elif min(g)<0:
        obs_examples.setdefault((d,state),(n,h,g,w,A.tolist()))
    if npass%256==0:
        print("batch",npass//256,dict(batch),flush=True); batch.clear()
print("proposals, distinct labeled proposals, smooth profiles, eligible profiles:",trials,len(attempted),len(profiles),npass)
print("remaining batch",dict(batch),"by dimension",dict(sorted(stats.items())))
print("negative gamma frequencies",sorted(freq.items()))
for k in sorted(obs_examples):
    print("first witness",k,obs_examples[k][:4])
print("survivors",len(survivors))
```
