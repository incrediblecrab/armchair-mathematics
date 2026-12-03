```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np

# Exhaust all connected independent-bag paths and cycles, even after padding
# the complement F with arbitrarily many isolated vertices. Padding shifts h
# and s equally, so neither m=n-s nor the missing-edge test changes.
#
# Three finite cutoffs for a STRICT counterexample:
# (1) For an edge uv, the repaired copy gives s other vertices independent
#     in F outside N[u] U N[v] (Prop. 2.5(1)). Adjoin the entire bag of u:
#     alpha(F) >= s+w_u. Since h=s+3, every nonisolated bag weighs <=3.
# (2) tau <= m-1: the nonisolated edges of an optimal retained set are
#     covered by two vertices of P4. Hence e(F)<=Delta*tau<=6*(m-1).
#     Comparing with f(m)=C(m,2)-p4(m) forces m<=13 and Delta>=floor(m/2).
# (3) For b>=5 choose a maximum-degree vertex v and an adjacent u of degree
#     at least two (an internal neighbor on a path). The triangle-free closed
#     neighborhood union has d(v)+d(u) vertices. The residual bags contain a
#     matching of size q=floor((b-5)/2) for paths, floor((b-4)/2) for cycles:
#     at most four consecutive sites were removed. The s independent vertices
#     avoid that union and omit at least q more vertices. Thus
#     q+2 <= m-Delta <= ceil(m/2) <= 7. So b<=16 on paths, <=15 on cycles.

def f(m):
    return m*(m-1)//2 - (m+3*(m%2))//2

@lru_cache(None)
def half(d):
    W=np.array(list(product((1,2,3),repeat=d)),dtype=np.int16).reshape(-1,d)
    ec=(W[:,:-1]*W[:,1:]).sum(axis=1,dtype=np.int16)
    a=b=np.zeros(len(W),dtype=np.int16)
    for x in W.T:
        a,b=b,np.minimum(a,b)+x
    mx=np.zeros(len(W),dtype=np.int16)
    for i in range(d-3):
        mx=np.maximum(mx,W[:,i:i+4].sum(axis=1,dtype=np.int16))
    return W,ec,np.minimum(a,b),mx

def search(b,cycle):
    E=[(i,i+1) for i in range(b-1)]+([(b-1,0)] if cycle else [])
    nb=[0]*b
    for i,j in E:
        nb[i]|=1<<j
        nb[j]|=1<<i
    full=(1<<b)-1
    outside=[full & ~(nb[i]|nb[j]|(1<<i)|(1<<j)) for i,j in E]

    @lru_cache(None)
    def profiles():
        # Enumerate exactly the nonisolated vertices BEFORE deleting a
        # distinguished edge; at most 4+2 such vertices are possible.
        P=[set() for _ in range(len(E)+1)]
        P[0].add((full,0,()))
        for z in range(2,min(b,6)+1):
            for A in combinations(range(b),z):
                mask=sum(1<<i for i in A)
                if any(not (nb[i]&mask) for i in A):
                    continue
                rem=full^mask
                for i in A:
                    rem &= ~nb[i]
                pairs=[(k,A.index(i),A.index(j)) for k,(i,j) in enumerate(E)
                       if i in A and j in A]
                for t in range(z,7):
                    for extra in combinations_with_replacement(range(z),t-z):
                        w=[1]*z
                        for i in extra:
                            w[i]+=1
                        if max(w)>3:
                            continue
                        ds=[0]*z
                        ec=0
                        for _,i,j in pairs:
                            ds[i]+=w[j]
                            ds[j]+=w[i]
                            ec+=w[i]*w[j]
                        if ec>4:
                            continue
                        req=tuple((A[i],w[i]) for i in range(z) if w[i]>1)
                        if t<=4 and ec<=3 and max(ds)<=2 and (t,ec)!=(3,3):
                            P[0].add((rem,t,req))
                        for k,i,j in pairs:
                            non=t-int(ds[i]==1)-int(ds[j]==1)
                            if non>4 or (non,ec-1)==(3,3):
                                continue
                            if any(ds[l]-int(l in (i,j) and w[l]==1)>2
                                   for l in range(z)):
                                continue
                            P[k+1].add((rem,t,req))
        return P

    def evaluations(W):
        @lru_cache(None)
        def alpha(mask):
            if not mask:
                return np.zeros(len(W),dtype=np.int16)
            x=mask&-mask
            i=x.bit_length()-1
            return np.maximum(alpha(mask^x),W[:,i]+alpha(mask&~(nb[i]|x)))
        @lru_cache(None)
        def penalty(req):
            v=np.zeros(len(W),dtype=np.int16)
            for i,t in req:
                v[W[:,i]<t]=-200
            return v
        def score(k):
            v=np.full(len(W),-200,dtype=np.int16)
            for rem,t,req in profiles()[k]:
                np.maximum(v,t+alpha(rem)+penalty(req),out=v)
            return v
        return alpha,score

    # Split the word in half. Reject a pair before materializing its word
    # only by proven bounds: tau>=tau_L+tau_R, and every consecutive block
    # of four internal sites is the neighborhood union of its middle edge.
    q=max(0,(b-(4 if cycle else 5))//2)
    L,el,tl,ml=half(b//2)
    R,er,tr,mr=half(b-b//2)
    coarse=clique=dense=0
    failed_example=None
    for off in range(0,len(L),64):
        sl=slice(off,off+64)
        ee=el[sl,None]+er[None,:]+L[sl,-1,None]*R[None,:,0]
        if cycle:
            ee+=L[sl,0,None]*R[None,:,-1]
        low=np.maximum(4,1+tl[sl,None]+tr[None,:])
        low=np.maximum(low,q+np.maximum(ml[sl,None],mr[None,:]))
        ii,jj=np.nonzero((low<=13)&(ee>f(low)))
        coarse+=len(ii)
        for t in range(0,len(ii),2048):
            i,j=ii[t:t+2048],jj[t:t+2048]
            W=np.concatenate((L[off+i],R[j]),axis=1)
            ef=ee[i,j]
            n=W.sum(axis=1,dtype=np.int16)
            alpha,_=evaluations(W)
            lm=np.maximum(4,n-alpha(full)+1)
            for rem in outside:
                lm=np.maximum(lm,n-alpha(rem))
            ix=np.flatnonzero((lm<=13)&(ef>f(lm)))
            clique+=len(ix)
            if not len(ix):
                continue
            W,ef,n,lm=W[ix],ef[ix],n[ix],lm[ix]
            _,score=evaluations(W)
            h=score(0)
            m=n-h+3
            # m>=lm enforces the necessary clique condition with the TRUE s.
            ix=np.flatnonzero((m>=lm)&(ef>f(m)))
            dense+=len(ix)
            if not len(ix):
                continue
            W,ef,n,h,m=W[ix],ef[ix],n[ix],h[ix],m[ix]
            _,score=evaluations(W)
            good=np.ones(len(W),dtype=bool)
            for k in range(len(E)):
                v=score(1+k)
                if failed_example is None and (v<h+1).any():
                    a=int(np.flatnonzero(v<h+1)[0])
                    failed_example=(tuple(map(int,W[a])),int(h[a]),E[k],
                                    int(max(h[a],v[a])),int(ef[a]-f(m[a])))
                good &= v==h+1
                if not good.any():
                    break
            if good.any():
                a=int(np.flatnonzero(good)[0])
                pad=max(0,7-int(h[a]))
                print("COUNTEREXAMPLE",b,cycle,"weights",W[a].tolist(),
                      "F isolates",pad,"n,s,m,h,ef,gap",
                      (int(n[a])+pad,int(h[a])+pad-3,int(m[a]),
                       int(h[a])+pad,int(ef[a]),int(ef[a]-f(m[a]))),
                      "deletion maxima",[int(max(h[a],score(1+k)[a]))+pad
                                         for k in range(len(E))],flush=True)
                return True
    print(("C" if cycle else "P")+str(b),"labelled words / coarse / clique-bound / "
          "exactly dense and clique-compatible / saturated winners:",
          (3**b,coarse,clique,dense,0),"first failed repair",failed_example,flush=True)
    return False

for b,c in [(b,c) for b in range(2,17) for c in (False,True)
            if not c or 3<=b<=15]:
    if search(b,c):
        break
```
