```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, gcd
from random import Random
from time import monotonic
import numpy as np
import networkx as nx
from scipy.spatial import ConvexHull

rng = Random(260328)
start = monotonic()
I = np.int64
def dotrows(X,Y): return X @ Y.T

@lru_cache(None)
def block(tag):
    if tag.startswith("S"):
        k = int(tag[1:])
        A = np.vstack([np.eye(k,dtype=I),-np.ones((1,k),dtype=I)])
        F = list(combinations(range(k+1),k))
    elif tag in ("P","H","F","D"):
        A = np.array({"H":[(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)],
                      "P":[(1,0),(1,1),(0,1),(-1,0),(-1,-1)],
                      "F":[(1,0),(1,1),(0,1),(-1,-1)],
                      "D":[(1,0),(0,1),(-1,0),(0,-1)]}[tag],dtype=I)
        F = [(i,(i+1)%len(A)) for i in range(len(A))]
    else:
        k = int(tag[1:])
        U = np.eye(k,dtype=I)
        A = np.vstack([U,-U,-np.ones((1,k),dtype=I)])
        if tag[0]=="V": A=np.vstack([A,np.ones((1,k),dtype=I)])
        F = ConvexHull(A).simplices
    return A,np.array(F,dtype=I)

def seed(tags):
    A = np.empty((0,0),dtype=I)
    F = np.empty((1,0),dtype=I)
    for tag in tags:
        R,S = block(tag)
        n,d = A.shape
        m,k = R.shape
        extra = np.zeros((m,d),dtype=I)
        if n and tag.startswith("S"):
            for _ in range(rng.randrange(k+1)):
                extra[-1] += A[rng.randrange(n)]
        A = np.vstack([np.hstack([A,np.zeros((n,k),dtype=I)]),np.hstack([extra,R])])
        F = np.hstack([np.repeat(F,len(S),axis=0),np.tile(S+n,(len(F),1))])
    return A, F

def validated(A,F):
    # Floating inverses are proposals only. The integer identities certify every basis.
    X=A[F]
    B=np.rint(np.linalg.inv(X.astype(float))).astype(I)
    assert max(np.max(np.abs(A)),np.max(np.abs(B)))<10**5
    assert np.all(X@B==np.eye(A.shape[1],dtype=I))
    H=B.sum(axis=2)
    heights=dotrows(H,A)
    assert np.max(heights)==1 and np.all((heights==1).sum(axis=1)==A.shape[1])
    return B,H

def additions(A,F,B,H):
    # Search ray additions, allowing several visible facets, not just star subdivisions.
    # A vertex on an old facet plane is excluded in this placing search.
    n,d=A.shape
    face=set()
    for j in (2,3):
        for J in combinations(range(d),j):
            face.update(map(tuple,np.sort(F[:,J],axis=1).tolist()))
    face=sorted(face)
    V=np.array([A[list(s)].sum(axis=0) for s in face])
    Z=dotrows(V,H)
    good=np.flatnonzero(~(Z==1).any(axis=1) & (Z>1).any(axis=1)).tolist()
    rng.shuffle(good)
    if not good: return
    ridges=defaultdict(list)
    for i,f in enumerate(F.tolist()):
        for j in range(d):
            ridges[tuple(sorted(f[:j]+f[j+1:]))].append((i,j))
    adj=np.empty(F.shape,dtype=I)
    for pair in ridges.values():
        assert len(pair)==2
        (i,j),(k,l)=pair
        adj[i,j]=k; adj[k,l]=i
    for p in good:
        vis=Z[p]>1
        ii,jj=np.nonzero(vis[:,None] & ~vis[adj])
        v=V[p]
        c=np.einsum('j,ij->i',v,B[ii,:,jj])
        if not np.all(c==1): continue
        newH=H[ii]+(1-Z[p,ii])[:,None]*B[ii,:,jj]
        heights=dotrows(newH,A)
        if np.max(heights)>1 or np.any((heights==1).sum(axis=1)!=d-1): continue
        NF=F[ii].copy()
        NF[np.arange(len(ii)),jj]=n
        NF=np.vstack([F[~vis],NF])
        if len(set(NF.ravel().tolist()))!=n+1: continue
        yield np.vstack([A,v]),NF,face[p]

def numerator(F,d):
    f=[1]
    for j in range(1,d//2+1):
        faces=set()
        for J in combinations(range(d),j):
            faces.update(map(tuple,np.sort(F[:,J],axis=1).tolist()))
        f.append(len(faces))
    h=[sum((-1)**(j-i)*comb(d-i,j-i)*f[i] for i in range(j+1)) for j in range(len(f))]
    g=[]
    for j,x in enumerate(h):
        g.append(x-sum(comb(d-2*i,j-i)*v for i,v in enumerate(g)))
    return tuple(h+h[(d-1)//2::-1]),tuple(g)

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
                a[i][k]=(q*a[i][k]-a[i][j]*a[j][k])//p
        p=q
    return s*a[-1][-1]

def screen(A,F,H):
    n,d=A.shape
    ed={tuple(sorted(e)) for f in F.tolist() for e in combinations(f,2)}
    A=np.vstack([A,np.zeros((1,d),dtype=I)])
    groups=defaultdict(list)
    for i,j in combinations_with_replacement(range(n+1),2):
        groups[tuple((A[i]+A[j]).tolist())].append((i,j))
    G=nx.empty_graph(n+1)
    for pairs in groups.values():
        fixed=pairs if len(pairs)==1 else [(i,j) for i,j in pairs if i==j or (i,j) in ed]
        if len(fixed)>1: return "pair conflict",fixed
        if fixed and fixed[0][0]!=fixed[0][1]: G.add_edge(*fixed[0])
    central=[set(f)|{n} for f in F.tolist()]
    for K in nx.find_cliques(G):
        if len(K)>d+1: return "oversized forced clique",K
        if any(set(K)<=f for f in central): continue
        X=A[K[1:]]-A[K[0]]
        index=0
        for J in combinations(range(d),len(X)):
            index=gcd(index,abs(det(X[:,J])))
            if index==1: break
        if index!=1: return ("dependent forced clique" if index==0 else "nonprimitive forced clique"),(K,index)
    return "SURVIVOR",None

@lru_cache(None)
def taglists(d,lo=0):
    alltags=("S1","S2","D","F","P","H","S3","S4","W4","V4","S5","S6","W6","V6","S7")
    out=[]
    for i in range(lo,len(alltags)):
        t=alltags[i]; k=block(t)[0].shape[1]
        if k==d: out.append((t,))
        if k<d: out.extend((t,)+s for s in taglists(d-k,i))
    return out

# Keep one hull per exact height-profile invariant. Different profiles imply
# lattice inequivalence; identical profiles need not imply equivalence.
seen=set(); gammas=Counter(); stats=Counter(); batch=Counter()
seeds=0; examined=0; survivors=[]; first=None
while monotonic()-start<225 and examined<1536 and seeds<5000:
    d=rng.choice((6,7))
    tags=list(rng.choice(taglists(d)))
    rng.shuffle(tags)
    A,F=seed(tags)
    B,H=validated(A,F)
    seeds+=1; path=[]
    for step in range(10):
        if step and len(A)>2*d:
            Z=dotrows(H,A)
            profile=(d,tuple(sorted(tuple(sorted(Counter(col).items())) for col in Z.T.tolist())))
            if profile not in seen:
                seen.add(profile)
                h,g=numerator(F,d)
                status,obs=screen(A,F,H) if min(g)<0 else ("nonnegative",None)
                stats[d,status]+=1; batch[status]+=1; examined+=1
                gammas[d,g]+=1
                if status=="SURVIVOR" and len(survivors)<4: survivors.append((A.tolist(),h,g))
                if min(g)<0 and first is None: first=(tags,path[:],A.tolist(),h,g,status,obs)
                if examined%256==0:
                    print("batch",examined//256,dict(batch),flush=True); batch.clear()
        if examined>=1536 or monotonic()-start>=225: break
        choice=next(additions(A,F,B,H),None)
        if choice is None: break
        A,F,face=choice
        path.append(face)
        B,H=validated(A,F)
print("remaining batch",dict(batch),"seed walks",seeds,"distinct height profiles tested",examined)
print("statuses",dict(stats))
print("negative gamma frequencies",[(k,v) for k,v in sorted(gammas.items()) if min(k[1])<0])
print("first negative (seed, added faces, rays, h, gamma, rejection, witness; origin indexed last)",first)
print("survivors (rays,h,gamma)",survivors)
```
