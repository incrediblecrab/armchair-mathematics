```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import permutations, product, combinations, combinations_with_replacement
from functools import lru_cache
import time
import numpy as np
from scipy.sparse import coo_matrix

p = 1009
start = time.monotonic()

@lru_cache(None)
def comp(n,d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+a for i in range(d+1) for a in comp(n-1,d-i))

@lru_cache(None)
def index(n,d):
    return {a:i for i,a in enumerate(comp(n,d))}

@lru_cache(None)
def scalar(n,L):
    # The leading exponent of each Artin derivative of Delta is rho-g.
    rho = tuple(range(n))
    signed = [(a,(-1)**sum(a[i]>a[j] for i,j in combinations(range(n),2)))
              for a in permutations(rho)]
    G = [g for g in product(*(range(j+1) for j in rho)) if sum(rho)-sum(g)==L]
    lead = [tuple(x-y for x,y in zip(rho,g)) for g in G]
    vec = [dict((tuple(x-y for x,y in zip(a,g)),sg) for a,sg in signed
                if all(x>=y for x,y in zip(a,g))) for g in G]
    return lead,vec

@lru_cache(None)
def coords(n):
    W=[(a,b,c) for a,b in combinations(range(n),2) for c in (a,b)]
    W += [w for a,b,c in combinations(range(n),3) for w in ((a,b,c),(a,c,b))]
    I={w:i for i,w in enumerate(W)}
    rev=[[] for _ in W]
    for a,b,c in product(range(n),repeat=3):
        if a==b: continue
        i,j=sorted((a,b)); s=1 if a<b else -1
        T=(((I[c,j,i],s),(I[c,i,j],-s)) if c<i else ((I[i,j,c],s),))
        for h,z in T: rev[h].append(((a,b,c),z))
    return W,rev

def elim(A,kernel=False):
    # Each floating-point dot is an exact integer (< 2^53).
    A=np.asarray(A,dtype=np.float64,order="C")%p
    nc=A.shape[1]; piv=[]; pieces=[]
    for l in range(0,nc,24):
        if not len(A): break
        t=min(24,nc-l); E=A[:,:t].astype(np.int32)
        used=np.zeros(len(A),bool); Y=[]; J=[]
        for h in range(t):
            nz=np.flatnonzero((~used)&(E[:,h]!=0))
            if not len(nz): continue
            y=int(nz[0]); used[y]=True; Y.append(y); J.append(h)
            if h+1<t:
                row=E[y,h+1:]*pow(int(E[y,h]),-1,p)%p
                E[:,h+1:]=(E[:,h+1:]-E[:,h,None]*row)%p
        if not J: A=A[:,t:]; continue
        C=A[Y].copy()
        for i,h in enumerate(J):
            z=C[i]*pow(int(C[i,h]),-1,p)%p
            C=(C-C[:,h,None]*z)%p; C[i]=z
        piv.extend(l+h for h in J)
        if kernel: pieces.append((l,J,C))
        R=A[~used]
        A=(R[:,t:]-R[:,J]@C[:,t:])%p
    if not kernel: return len(piv)
    F=sorted(set(range(nc))-set(piv))
    K=np.zeros((nc,len(F)))
    K[F,np.arange(len(F))]=1
    for l,J,C in reversed(pieces): K[[l+h for h in J]]=(-C@K[l:])%p
    return K.astype(np.int32)

def level(n,B,profiles):
    W,rev=coords(n); nw=len(W); alphabet=range(n)
    offsets={}; t=0
    for k in range(1,B+1):
        offsets[k]=t; t+=len(comp(n,B-k))*(n*n+n)

    @lru_cache(None)
    def block(h,r):
        w=W[h]; s=tuple(int(w.count(j)>r[j]) for j in alphabet)
        _,vec=scalar(n,B-sum(s))
        ri=[]; ci=[]; dat=[]
        for col,v in enumerate(vec):
            for a,sg in v.items():
                b=tuple(x+y for x,y in zip(a,s))
                for (i,j,z),sign in rev[h]:
                    for k in range(1,b[i]+1):
                        cap=r[i]+3*(b[i]-k)
                        bp=b[:i]+(b[i]-k,)+b[i+1:]
                        row=offsets[k]+index(n,B-k)[bp]*(n*n+n)
                        if (j==i)+(z==i)<=cap:
                            ri.append(row+n*j+z); ci.append(col); dat.append(sg*sign)
                        if i==z and (j==i)<=cap:
                            ri.append(row+n*n+j); ci.append(col); dat.append(sg*sign)
        return len(vec),np.asarray(ri,np.int32),np.asarray(ci,np.int32),np.asarray(dat,np.int16)

    def mixed(r):
        N=0; rr=[]; cc=[]; vv=[]
        for h,w in enumerate(W):
            reduced_r=tuple(x if j in w else 2 for j,x in enumerate(r))
            d,i,j,v=block(h,reduced_r)
            rr.append(i); cc.append(j+N); vv.append(v); N+=d
        rows=np.concatenate(rr); _,rows=np.unique(rows,return_inverse=True)
        M=coo_matrix((np.concatenate(vv),(rows,np.concatenate(cc))),
                     shape=(int(rows.max())+1 if len(rows) else 0,N)).tocsr()
        M.eliminate_zeros()
        return M[np.diff(M.indptr)!=0].toarray()

    full=(2,)*n; A=mixed(full); K=elim(A,True)
    assert not np.any((A.astype(np.int32)@K)%p)
    U=K.shape[1]
    _,unvec=scalar(n,B); d=len(unvec)
    assert K.shape[0]==nw*d

    @lru_cache(None)
    def select(s):
        lead,_=scalar(n,B-sum(s))
        points=[tuple(x+y for x,y in zip(a,s)) for a in lead]
        return np.array([[v.get(a,0) for v in unvec] for a in points],
                        dtype=np.int32).reshape(len(lead),d)

    matches=0; ans=[]; errors=[]
    for r in profiles:
        if r==full: hcap=image=U
        else:
            C=mixed(r); hcap=C.shape[1]-elim(C)
            projections=[]
            for h,w in enumerate(W):
                s=tuple(int(w.count(j)>r[j]) for j in alphabet)
                projections.append((select(s)@K[h*d:(h+1)*d])%p)
            image=elim(np.vstack(projections))
        ans.append(hcap)
        if image==hcap: matches+=1
        else: errors.append((r,hcap,image))
    print("n,B",n,B,"unrestricted",U,"profiles matched",matches,"/",len(profiles),
          "capped nullities",ans,"errors",errors,"seconds",round(time.monotonic()-start,1),
          flush=True)
    block.cache_clear(); select.cache_clear()
    return ans

for n in (4,5):
    profiles=list(combinations_with_replacement(range(3),n))
    print("lex cap order",n,profiles,flush=True)
    top=n*(n-1)//2
    Bs=list(range(3,7+(n==5)))+[B for B in range(top+4) if B not in range(3,7+(n==5))]
    for B in Bs:
        if time.monotonic()-start>235:
            print("time guard before",n,B,flush=True)
            raise SystemExit
        level(n,B,profiles)
```
