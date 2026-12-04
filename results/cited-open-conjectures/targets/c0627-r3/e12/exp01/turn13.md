```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

@lru_cache(None)
def space(a):
    w=3**np.arange(a)
    g=(np.arange(3**a)[:,None]//w%3).astype(np.int16)
    neg=((-g%3)@w).astype(np.int16)
    add=np.stack([((g+x)%3)@w for x in g]).astype(np.int16)
    return w,g,neg,add

def rank(X):
    X=np.array(X,dtype=np.int16)%3
    k=0
    for j in range(X.shape[1]):
        h=next((v for v in range(k,len(X)) if X[v,j]),None)
        if h is None: continue
        X[[k,h]]=X[[h,k]]; X[k]=X[k]*X[k,j]%3
        v=X[:,j].copy(); v[k]=0
        X=(X-v[:,None]*X[k])%3; k+=1
        if k==len(X): break
    return k

def frames(a):
    w,g,neg,add=space(a); Q=len(g)
    base=[0]+w.tolist()
    seen=set(); out=[]
    for tail in combinations(sorted(set(range(Q))-set(base)),6-a):
        seq=tuple(sorted(base+list(tail)))
        if seq in seen: continue
        if any(neg[add[i,j]] in seq for i,j in combinations(seq,2)): continue
        U=np.array(seq); aut=[]
        for o in U:
            for bs in combinations([i for i in U if i!=o],a):
                B=(g[list(bs)]-g[o])%3
                if rank(B)<a: continue
                inv=np.empty(Q,int); inv[(g@B%3)@w]=np.arange(Q)
                coords=g[inv[add[neg[o],U]]]
                for p in permutations(range(a)):
                    key=tuple(sorted((coords[:,p]@w).tolist()))
                    seen.add(key)
                    if key==seq:
                        aut.append(B[list(p)])
        # Each linear part is represented; changing the origin to the
        # sum of the seven sites removes the translation part.
        center=int((g[U].sum(axis=0)%3)@w)
        V=add[neg[center],U]
        maps=[]
        for B in aut:
            f=((g@B)%3)@w
            assert set(f[V])==set(V)
            maps.append(np.minimum(f,neg[f]))
        out.append((V,np.asarray(maps,np.int16)))
    return out

@lru_cache(None)
def quotient(n,c,full):
    if any(h%3==0 and n>=h+2*c and
           (c==1 or (c<=3 and h>=9)) for h in full): return True
    allowed=[h for h in range(1,n+1) if h not in full]
    rows=[]
    for q in (1,3,9):
        for t in range(2*c+q,n+1):
            for alpha in range(q):
                rows.append([(-1)**h*comb(n-h,t-h)%3 if h<=t and h%q==alpha
                             else 0 for h in allowed+[0]])
    R=np.array(rows,np.int16)
    return bool(len(R) and rank(R)>rank(R[:,:-1]))

@lru_cache(None)
def splits(f):
    ans=[]
    for a in range(f[0]+1):
        for b in range(f[1]+1):
            for c in range(b%3,f[2]+1,3):
                if a+b+c>=3: ans.append((a+b+c,(a,b,c)))
    return ans

def classify(M,b,r):
    n=2*r+3; c=r-b
    w,g,neg,add=space(b); Q=len(g)
    D=np.zeros((19,Q),bool); D[0,0]=True
    for x in M: D[1:] |= D[:-1][:,add[neg[x]]]
    assert D[18,0]
    if D[3,0]: return "triple",None
    H={h:np.flatnonzero(~D[h-3]) for h in range(3,n+1)}
    sz={h:len(v) for h,v in H.items()}
    full=tuple(h for h in H if sz[h]==0)
    if c and quotient(n,c,full): return "quotient forced",None
    if not c and full: return "full layer",None
    if c>1: return "residual",("quotient",c,full)
    ds={}
    def differences(h):
        if h not in ds:
            delta=np.ones(Q,bool)
            if 2*sz[h]<=Q:
                delta[:]=False
                delta[add[np.ix_(H[h],neg[H[h]])]]=True
            ds[h]=delta
        return ds[h]
    def dtest(size,hs):
        allowed=np.ones(Q,bool)
        for h in hs: allowed &= differences(h)
        return int(allowed.sum())>=(size+1)//2
    if not c:
        if any(sz[h]<min(h+1,(n+1)//2) for h in H if h<n):
            return "prefix sites",None
        if not dtest(n,range(3,n)): return "tail differences",None
        m,h=min((sz[h],h) for h in H if h<=n-2)
        return "residual",("clique",h,m)
    survive=[]
    for f0 in range(n+1):
        for f1 in range(n-f0+1):
            f=(f0,f1,n-f0-f1); S=splits(f)
            if any(sz[h]==0 for h,s in S): continue
            if any(sz[h]<min(max(t,size-t)+1,(size+1)//2)
                   for h,s in S for size,t in zip(f,s) if 0<t<size): continue
            if all(dtest(size,{h for h,s in S if 0<s[j]<size})
                   for j,size in enumerate(f) if size>2):
                survive.append(f)
    if not survive: return "quotient fibre/prefix/differences",None
    return "residual",("quotient1",len(survive),survive[:2])

counts=Counter(); remaining=[]; catalogs={}
for a in range(3,7):
    data=frames(a)
    print("shared seven affine rank",a,"number of frame classes",len(data),
          "automorphism orders",[len(z) for _,z in data],flush=True)
    for tag,(U,F) in enumerate(data):
        Q=3**a; _,_,neg,_=space(a)
        sites=np.flatnonzero(np.arange(Q)<=neg)
        # Completions of either nine are a sign pair. Enumerate inside
        # the frame span, then one or two new independent directions.
        pairs={(int(x),int(y)) for j,x in enumerate(sites) for y in sites[j:]}
        jobs=[]
        for x,y in sorted(pairs):
            if (x,y) not in pairs: continue
            p=F[:,x]; q=F[:,y]
            pairs.difference_update(zip(np.minimum(p,q),np.maximum(p,q)))
            jobs.append((a,x,y))
        labels=set(sites.tolist())
        for z in sites:
            if z not in labels: continue
            labels.difference_update(F[:,z].tolist())
            jobs.extend([(a+1,Q,int(z)),(a+1,Q,Q+int(z))])
        jobs.append((a+2,Q,3*Q))
        for b,x,y in jobs:
            if b>7: continue
            _,_,minus,_=space(b)
            M=list(U)+[x,int(minus[x])]+list(U)+[y,int(minus[y])]
            for r in range(max(b,6),8):
                kind,detail=classify(M,b,r)
                counts[r,a,b,kind]+=1
                if detail:
                    remaining.append((r,a,tag,b,x,y,detail))
                    catalogs[a,tag]=U.tolist()
    print("after frame dimension",a,"unresolved",len(remaining),flush=True)
for r in (6,7):
    total=Counter()
    for (rr,a,b,k),v in counts.items():
        if rr==r: total[k]+=v
    rr=[z for z in remaining if z[0]==r]
    print("rank",r,"exhaustive shared-seven model counts",dict(total),
          "residual signatures",dict(Counter((a,b,d[0]) for _,a,_,b,_,_,d in rr)),
          "residuals (first 70)",rr[:70],flush=True)
print("centered frame catalogs for residuals",catalogs,flush=True)
```
