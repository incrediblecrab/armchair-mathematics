```python
import base64, zlib, itertools as it, time
from functools import lru_cache
from collections import Counter
import numpy as np

@lru_cache(None)
def geom(d):
    p=3**np.arange(d); V=np.arange(3**d)[:,None]//p%3
    A=np.zeros((len(V),len(V)),np.int16)
    for i,w in enumerate(p):
        c=V[:,i].astype(np.int16); A+=(c[:,None]+c)%3*np.int16(w)
    return A,(-V%3@p).astype(np.int16),V,p

@lru_cache(None)
def perms(p):
    return np.array(list(it.permutations(3**np.arange(p)))).T
def key(F):
    Z=np.sort(F@perms(F.shape[1]),axis=0)
    return tuple(Z[:,np.lexsort(Z[::-1])[0]])
def E(K,p):
    return np.array(K)[:,None]//(3**np.arange(p))%3
def orbit(K,p):
    seen={K}; stack=[K]
    while stack:
        F=E(stack.pop(),p)
        for i,j in zip(*F.nonzero()):
            x=F[:,j]
            T=F.copy(); T[:,j]=0; T[i,j]=1
            r=x[i]*T[i]%3; T-=x[:,None]*r; T[i]=r
            k=key(T%3)
            if k not in seen: seen.add(k); stack.append(k)
    return seen

# Exact lower bounds for every cap of m<=9 distinct points, stratified
# by affine dimension. No line-free cap of dimension <=2 has >4 points:
# in dimension two, five points would have ten pairs in four directions,
# each direction containing at most two pairs.
bounds={}
for d in range(8):
    A,N,V,P=geom(d); s=d+1
    bary=np.column_stack(((1-V.sum(1))%3,V))
    reps=[(0,)*s]
    last=min(9,[1,2,4,9,9,9,9,9][d])
    for m in range(s,last+1):
        p=m-s; seen=set(); nxt=[]
        row=np.full(m+1,10000,int)
        for K in reps:
            F=E(K,p); u=(0,*map(int,P),*map(int,P@F[1:]))
            vals=np.array([0],np.int16); sizes=np.array([0],np.int8)
            for x in u:
                vals=np.r_[vals,A[x,vals]]; sizes=np.r_[sizes,sizes+1]
            row=np.minimum(row,[len(np.unique(vals[sizes==j])) for j in range(m+1)])
            if m==last: continue
            ban=set(u)|{int(N[A[x,y]]) for x,y in it.combinations(u,2)}
            for x,col in enumerate(bary):
                if x in ban or any(K[i]==K[i+1] and col[i]>col[i+1] for i in range(s-1)): continue
                z=key(np.column_stack((F,col)))
                if z not in seen:
                    orb=orbit(z,p+1); seen.update(orb); nxt.append(min(orb))
        if reps: bounds[m,d]=row
        reps=nxt

L={0:np.array([1])}
for m in range(1,10):
    L[m]=np.min([r for (n,d),r in bounds.items() if n==m],axis=0)
for m in (10,11):
    # A 10-cap has rank >=4: an affine 3-flat has cap bound 9, but we
    # need not invoke that fact. Instead take an arbitrary nine terms.
    L[m]=np.array([max(L[9][j-t] for t in range(m-9+1) if 0<=j-t<=9)
                   for j in range(m+1)])
print("cap restricted-sum lower bounds", {m:r.tolist() for m,r in L.items()},flush=True)

A,N,V,P=geom(7); H=len(N)
extras=np.frombuffer(zlib.decompress(base64.b85decode("c-p(k^o`Aeg_om=LzX>>ql*IoChG&!")),dtype='<u2')
def layers(seq):
    R=np.zeros((len(seq)+1,H),bool); R[0,0]=1
    for i,x in enumerate(seq): R[1:i+2]|=R[:i+1,A[N[x]]]
    return R
def total(seq):
    s=0
    for x in seq: s=int(A[s,x])
    return s
def hreps(u,hs):
    C=V[list(u[8:])]
    E=np.column_stack(((1-C.sum(1))%3,C)).T
    groups={}
    for i,r in enumerate(E): groups.setdefault(tuple(r),[]).append(i)
    B=np.column_stack(((1-V.sum(1))%3,V))[N[hs]]
    for g in groups.values(): B[:,g]=np.sort(B[:,g],axis=1)
    return np.unique(N[B[:,1:]@P],return_counts=True)
def additional(u):
    Q=np.ones((12,H),bool)
    for x,y in it.combinations(set(u),2): Q[1,N[A[x,y]]]=0
    for c,k in Counter(u).items():
        if k<2: continue
        m=2*k; rest=tuple(x for x in u+u if x!=c)
        for length,target,avail in (
            [(t,(0,c,N[c])[t%3],rest) for t in range(max(1,6-m),m+2)]+
            [(t,0,rest+(c,)*(m-3)) for t in (3,6)]):
            D=layers(avail)
            for j in range(length+1):
                Q[j]&=~D[length-j,A[target,N]]
    return Q
def domains(u,R,h,Q):
    w=A[h,total(u)] # w=h-sigma(U^2)=h+sigma(U)
    T=Q&~(R[15:3:-1,N]|R[14:2:-1,A[h,N]])
    T&=T[::-1,A[w,N]].copy()
    return T,w
def hist(X,Y):
    return np.bincount(A[np.ix_(X,Y)].ravel(),minlength=H)

start=time.monotonic()
for i,extra in enumerate(extras):
    u=(0,*map(int,P),int(extra)); R=layers(u+u); Q=additional(u)
    stats=Counter(); peaks=Counter(); worst=None
    for h,weight in zip(*hreps(u,np.flatnonzero(~R[14]))):
        stats["h"]+=1
        T,w=domains(u,R,h,Q)
        if np.any(T.sum(1)<L[11]): continue
        stats["layer"]+=1
        # A fixed singleton x leaves 10 cap points. Every one of their
        # five-sums b lies in T5 and w-x-b lies in T5.
        F=np.flatnonzero(T[5])
        X=np.flatnonzero(T[1]&(hist(F,F)[A[w,N]]>=L[10][5]))
        for j in (4,3,2,1):
            if len(X)<11: break
            J=np.flatnonzero(T[j])
            X=X[T[j+1,A[np.ix_(X,J)]].sum(1)>=L[10][j]]
        if len(X)<11: continue
        stats["singleton"]+=1; peaks["singleton"]=max(peaks["singleton"],len(X))
        # Two distinct singled-out points x,y leave nine others. For
        # every four-sum b of those nine, b+x and b+y both belong to T5.
        diff=hist(N[F],F)>=L[9][4]
        for j in (3,2):
            J=np.flatnonzero(T[j+1])
            diff&=hist(N[J],J)>=L[9][j]
        G=diff[A[np.ix_(N[X],X)]] & T[2,A[np.ix_(X,X)]]
        for c in set(u): G &= A[np.ix_(X,X)]!=N[c]  # distinct pair plus core point
        np.fill_diagonal(G,False)
        while len(X)>=11:
            good=G.sum(1)>=10
            if good.all(): break
            X=X[good]; G=G[np.ix_(good,good)]
        if len(X)<11: continue
        stats["graph"]+=1; peaks["graph"]=max(peaks["graph"],len(X))
        # For a fixed x impose all its layer constraints before pairing it
        # with y. Among the nine remaining points, the complementary 4-
        # and 5-subsets have total w-x-y.
        for ix,x in enumerate(X):
            iy=np.flatnonzero(G[ix,ix+1:])+ix+1
            if not len(iy): continue
            B4=np.flatnonzero(T[4]&T[5,A[x]])
            B5=T[5]&T[6,A[x]]
            sums=A[w,N[A[x,X[iy]]]]
            cnt=B5[A[np.ix_(sums,N[B4])]].sum(1)
            bad=iy[cnt<L[9][4]]
            G[ix,bad]=G[bad,ix]=False
        while len(X)>=11:
            good=G.sum(1)>=10
            if good.all(): break
            X=X[good]; G=G[np.ix_(good,good)]
        if len(X)<11: continue
        stats["pair"]+=1; stats["weighted_pair"]+=int(weight)
        peaks["pair"]=max(peaks["pair"],len(X))
        item=(len(X),int(G.sum())//2,int(h))
        if worst is None or item>worst: worst=item
    print("rank7 core",i,"extra",int(extra),"stages",dict(stats),"max domains",dict(peaks),
          "largest residual (vertices,edges,h)",worst,"elapsed",round(time.monotonic()-start,1),flush=True)
```
