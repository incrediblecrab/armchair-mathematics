```python
import itertools as I, math, time, base64, zlib
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(None)
def geo(d):
    P=3**np.arange(d)
    V=np.arange(3**d)[:,None]//P%3
    A=np.zeros((len(V),len(V)),np.int16)
    for i,p in enumerate(P):
        x=V[:,i].astype(np.int16)
        A+=((x[:,None]+x)%3)*np.int16(p)
    return A,(-V%3@P).astype(np.int16),V

@lru_cache(None)
def perms(p):
    return np.array(list(I.permutations(3**np.arange(p)))).T
def key(F):
    Z=np.sort(F@perms(F.shape[1]),axis=0)
    return tuple(Z[:,np.lexsort(Z[::-1])[0]])
def E(K,p):
    return np.array(K)[:,None]//(3**np.arange(p))%3
def unpack(K,p):
    d=len(K)-1
    return (0,*(3**i for i in range(d)),*map(int,3**np.arange(d)@E(K,p)[1:]))
def orbit(K,p):
    seen={K}; stack=[K]
    while stack:
        F=E(stack.pop(),p)
        for i,j in zip(*F.nonzero()):
            x=F[:,j]
            T=F.copy(); T[:,j]=0; T[i,j]=1
            r=x[i]*T[i]%3
            T-=x[:,None]*r
            T[i]=r
            k=key(T%3)
            if k not in seen:
                seen.add(k); stack.append(k)
    return seen
def cores(d):
    A,N,V=geo(d)
    bary=np.column_stack(((1-V.sum(1))%3,V))
    s=d+1; reps=[(0,)*s]
    for p in range(1,10-s):
        seen=set(); nxt=[]
        for K in reps:
            F=E(K,p-1); u=unpack(K,p-1); pts=set(u)
            ban={N[A[a,b]] for a,b in I.combinations(pts,2)}
            if len(pts)<len(u): ban|=pts
            for x,col in enumerate(bary):
                if x in ban or any(K[i]==K[i+1] and col[i]>col[i+1] for i in range(s-1)): continue
                z=key(np.column_stack((F,col)))
                if z not in seen:
                    orb=orbit(z,p); seen.update(orb); nxt.append(min(orb))
        reps=sorted(nxt)
    return [unpack(k,9-s) for k in reps]
def layers(seq,d):
    A,N,V=geo(d)
    R=np.zeros((len(seq)+1,len(N)),bool); R[0,0]=1
    for i,x in enumerate(seq):
        R[1:i+2]|=R[:i+1,A[N[x]]]
    return R
def keep(u,d,R):
    A,N,V=geo(d)
    if R[15,0]: return False
    for c,k in Counter(u).items():
        if k<2: continue
        T=layers(tuple(x for x in u+u if x!=c),d)
        if T[3,0] or T[6,0]: return False
        for t in range(max(1,6-2*k),2*k+2):
            if T[t,(0,c,N[c])[t%3]]: return False
    return True
def profiles(f):
    A,N,V=geo(f); n=len(N); aut=[]
    for cols in I.product(range(n),repeat=f):
        im=np.zeros(n,int)
        for i,x in enumerate(cols):
            im=A[im,np.choose(V[:,i],[0,x,N[x]])]
        if len(set(im))==n: aut.append(im)
    def comps(m,a):
        if a==1: yield (m,); return
        for k in range(m+1):
            for tail in comps(m-k,a-1): yield (k,)+tail
    done=set()
    for v in comps(11,n):
        if v in done: continue
        ar=np.array(v); orb={tuple(ar[f]) for f in aut}; done.update(orb)
        M=np.zeros((12,n),int); M[0,0]=1; used=0; h=0
        for x,m in enumerate(v):
            if not m: continue
            h=A[h,(0,x,N[x])[m%3]]
            old=M.copy()
            for t in range(1,m+1):
                y=(0,x,N[x])[t%3]
                b=max(m-t+1,t+1) if t<m else 1
                L=old[:used+1,A[N[y]]]
                sl=M[t:t+used+1]
                np.maximum(sl,np.where(L,np.maximum(b,L),0),out=sl)
            used+=m
        yield v,len(orb),h,M

for d in range(3,8):
    A,N,V=geo(d); H=len(N)
    rows=[]
    for u in cores(d):
        R=layers(u+u,d)
        if keep(u,d,R): rows.append((u,R))
    extras=np.array([u[d+1:] for u,R in rows],dtype='<u2')
    print("d",d,"open",len(rows),"extras zlib/base85",
          base64.b85encode(zlib.compress(extras.tobytes(),9)).decode(),flush=True)
    holes=np.array([H-R.sum(1) for u,R in rows])
    print("holes for j=0..11, min/max:",holes[:,15:3:-1].min(0).tolist(),
          holes[:,15:3:-1].max(0).tolist(),flush=True)
    if d in (3,4):
        for i,(u,R) in enumerate(rows):
            print(i,"j with full R[15-j]:",np.flatnonzero(R[15:3:-1].all(1)).tolist())
    if d in (5,6):
        pr=list(profiles(7-d))
        bounds=np.array([m[:,0] for v,k,h,m in pr])
        ok=(bounds[None,:,:]<=holes[:,None,15:3:-1]).all(2)
        print("profile orbits",len(pr),"surviving core/profile orbits",int(ok.sum()),
              "surviving cores",int(ok.any(1).sum()),
              "by hq",dict(Counter(int(pr[j][2]) for i,j in zip(*ok.nonzero()))),
              "with orbit weights",sum(pr[j][1] for i,j in zip(*ok.nonzero())),flush=True)
    if d==7:
        for i,(u,R) in enumerate(rows):
            good=np.ones(H,bool)
            for x,y in I.combinations(set(u),2): good[N[A[x,y]]]=0
            if len(set(u))<9:
                for x,k in Counter(u).items():
                    if k==1: good[x]=0
            hs=np.flatnonzero(~R[14]); stats=[]
            for h in hs:
                T=~(R[15:9:-1,N]|R[14:8:-1,A[h,N]])
                T[1]&=good
                sizes=T.sum(1)
                if np.all(sizes>=[1,11,10,9,8,7]): stats.append(sizes[1:])
            print("full rank core",i,"h tested",len(hs),"pass",len(stats),
                  "A1..A5 min/max",(np.min(stats,0).tolist(),np.max(stats,0).tolist()) if stats else "-",flush=True)
```
