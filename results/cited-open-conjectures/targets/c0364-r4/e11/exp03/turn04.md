```python
from itertools import accumulate, permutations, zip_longest, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from math import lcm, ceil
import time
import numpy as np
from scipy.optimize import linprog
import sympy as sp

start = time.monotonic()
class Budget(Exception): pass
def clock():
    if time.monotonic()-start > 247: raise Budget

def pad(p,n): return tuple(p)+(0,)*(n-len(p))
def trim(p): return tuple(a for a in p if a)
def add(a,b): return tuple(x+y for x,y in zip_longest(a,b,fillvalue=0))
def conj(p): return tuple(sum(a>=j for a in p) for j in range(1,max(p,default=0)+1))
def trans(B): return tuple(map(conj,B))
def profile(B):
    l,m,v=B
    l=pad(l,len(v))
    return tuple(b-a for a,b in zip(l,v)),trim(m),tuple(a-b for a,b in zip(l,l[1:]))
def boundary(w,m,g):
    l=tuple(accumulate((0,)+g[::-1]))[::-1]
    return l,m,add(l,w)
def orientations(B):
    n=len(B[2])
    def norm(p):
        p=pad(p,n)
        return tuple(x-p[-1] for x in p)
    def dual(p): return tuple(p[0]-x for x in p[::-1])
    a,b,c=map(norm,B)
    for x,y,z in permutations((a,b,dual(c))):
        v=dual(z)
        t,rem=divmod(sum(x)+sum(y)-sum(v),n)
        assert not rem and t>=0
        yield trim(x),trim(y),tuple(a+t for a in v)

# Find a tableau other than the explicitly banned ones. A finite radius restricts
# only the search for an extra witness; no negative conclusion uses such a search.
def find(w,m,g,ban,anchor=None,radius=None):
    n,k=len(w),len(m)
    ban=[tuple(tuple(map(int,r)) for r in X) for X in ban]
    calls=0
    @lru_cache(None)
    def rec(i,u,prev,mask):
        nonlocal calls
        calls+=1
        if calls%1024==0: clock()
        if i==n: return () if not mask and u==m else None
        rem=n-i-1
        lo=[max(0,m[j+rem]-u[j]) if j+rem<k else 0 for j in range(k)]
        hi=[min(m[j]-u[j],u[j-1]-u[j]) if j else m[0]-u[0] for j in range(k)]
        if radius is not None:
            for j in range(k):
                lo[j]=max(lo[j],int(anchor[i,j])-radius)
                hi[j]=min(hi[j],int(anchor[i,j])+radius)
        if any(a>b for a,b in zip(lo,hi)): return None
        L,H=[0]*(k+1),[0]*(k+1)
        for j in reversed(range(k)):
            L[j],H[j]=L[j+1]+lo[j],H[j+1]+hi[j]
        if not L[0]<=w[i]<=H[0]: return None
        cap=[g[i-1]+z for z in (0,*accumulate(prev[:-1]))] if i else [w[i]]*k
        row=[0]*k
        def fill(j,left):
            if j==k:
                r=tuple(row)
                nxt=sum((1<<h) for h,t in enumerate(ban) if mask&(1<<h) and t[i]==r)
                tail=rec(i+1,tuple(a+b for a,b in zip(u,r)),r,nxt)
                return None if tail is None else (r,)+tail
            rg=range(max(lo[j],left-H[j+1]),min(hi[j],left-L[j+1],cap[j]-w[i]+left)+1)
            if anchor is not None and len(rg)>1:
                rg=sorted(rg,key=lambda x:abs(x-int(anchor[i,j])))
            for x in rg:
                row[j]=x
                ans=fill(j+1,left-x)
                if ans is not None: return ans
            return None
        return fill(0,w[i])
    ans=rec(0,(0,)*k,(0,)*k,(1<<len(ban))-1)
    rec.cache_clear()
    return ans

@lru_cache(None)
def system(n,k):
    I,J=np.array([(i,j) for i in range(n) for j in range(min(i+1,k))]).T
    F=np.array([I==i for i in range(n)]+[J==j for j in range(k)],dtype=int)
    A=list(-np.eye(len(I),dtype=int))
    idx=[-1]*len(A)
    for i in range(n):
        for j in range(1,k):
            A.append(((I<=i)&(J==j)).astype(int)-((I<i)&(J==j-1)))
            idx.append(-1)
    for i in range(n-1):
        for j in range(k):
            A.append(((I==i+1)&(J<=j)).astype(int)-((I==i)&(J<j)))
            idx.append(i)
    return I,J,F,np.array(A),np.array(idx)
def modrank(B):
    B=B.copy()%1009
    r=0
    for j in range(B.shape[1]):
        hits=np.flatnonzero(B[r:,j])
        if len(hits):
            i=r+int(hits[0])
            B[[r,i]]=B[[i,r]]
            z=B[r]*pow(int(B[r,j]),-1,1009)%1009
            B[r+1:]=(B[r+1:]-B[r+1:,j,None]*z)%1009
            r+=1
            if r==len(B): break
    return r
def ration(x):
    v=[Q(float(a)).limit_denominator(10**6) for a in x]
    d=lcm(*(a.denominator for a in v))
    return d,np.array([int(a*d) for a in v],dtype=object)
def minor(u,v):
    a=int(np.flatnonzero(u)[0])
    c=np.flatnonzero(u[a]*v-v[a]*u)
    return (a,int(c[0])) if len(c) else None

plane_cache=set()
def hull(n,k,F,A,b,S,kept):
    # Offset coordinates: S[0]=0. Inequalities unbounded above are omitted.
    B=A[kept]
    b=b[kept]
    s=b[:,None]-B@S.T
    assert (s>=0).all() and not np.any(F@S.T)
    u,v=S[1:]
    a,c=minor(u,v)
    det=int(u[a]*v[c]-v[a]*u[c])
    def escape(C,den,D):
        D=np.array(D,dtype=object)
        left,rate=den*b-B@C,B@D
        assert min(left,default=0)>=0 and not any(F@D)
        t=min([Q(1)]+[Q(int(x),int(y)) for x,y in zip(left,rate) if y>0])/2
        assert t>0
        z=[(int(x)+t*int(y))/den for x,y in zip(C,D)]
        q=lcm(*(x.denominator for x in z))
        W=np.array([int(q*x) for x in z],dtype=object)
        alpha=Q(int(W[a]*v[c]-W[c]*v[a]),det)
        beta=Q(int(u[a]*W[c]-u[c]*W[a]),det)
        off=next((i for i in range(len(u)) if W[i]!=alpha*u[i]+beta*v[i]),None)
        assert off is not None or min(alpha,beta)<0 or alpha+beta>q
        assert (B@W<=q*b).all() and not any(F@W)
        return q,W,(a,c,off,str(alpha),str(beta))
    for j in range(3):
        h,i=(j+1)%3,(j+2)%3
        if not np.any((s[:,i]==0)&(s[:,h]==0)&(s[:,j]>0)):
            return escape(S[i]+S[h],2,S[i]+S[h]-2*S[j])
    tight=np.flatnonzero(kept)[(s==0).all(axis=1)&(B!=0).any(axis=1)]
    key=n,k,tuple(tight)
    if key in plane_cache: return None
    T=A[tight]
    sol=linprog(T.sum(axis=0),A_ub=T,b_ub=np.zeros(len(T)),A_eq=F,b_eq=np.zeros(len(F)),
                bounds=(-1,1),method="highs")
    assert sol.success
    _,D=ration(sol.x)
    assert not any(F@D) and (T@D<=0).all()
    if any(T@D): return escape(S.sum(axis=0),3,D)
    den,Y=ration(np.r_[sol.ineqlin.marginals,sol.eqlin.marginals])
    pos=den-Y[:len(T)]
    assert (pos>0).all() and (T.T@pos==F.T@Y[len(T):]).all()
    L=np.vstack((F,T))
    if modrank(L)<len(u)-2:
        K=sp.Matrix(L.tolist()).nullspace()
        for d in K:
            q=lcm(*(int(x.q) for x in d))
            D=np.array([int(q*x) for x in d],dtype=object)
            if any(det*D-(D[a]*v[c]-D[c]*v[a])*u-(u[a]*D[c]-u[c]*D[a])*v):
                return escape(S.sum(axis=0),3,D)
        assert len(K)==2
    plane_cache.add(key)
    return None

tot=Counter()
def explore(name,w,m,g,X,r,e,t,stable,h,st):
    n,k=len(w),len(m)
    I,J,F,A,idx=system(n,k)
    loww=list(w); loww[r]+=t
    lowm=list(m); lowm[0]+=t
    lowg=list(g)
    if r: lowg[r-1]+=t
    lowg[r]=h
    S=np.delete(X,e,axis=0).copy()
    S[:,r,0]+=t
    loww,lowm,lowg=map(tuple,(loww,lowm,lowg))
    base=S[0][:, :].copy()
    b=np.array([0 if i<0 else lowg[i] for i in idx])-A@base[I,J]
    V=S[:,I,J]-base[I,J]
    assert (A@V.T<=b[:,None]).all()
    # a_i = number of translated 1s in row i. y_i = independent additional
    # inner gap, irrelevant at the cut interface. For t at its final breakpoint,
    # row r is also a free ray. All resulting offset slacks are nondecreasing.
    params=[("a",i) for i in range(n) if i!=r or stable]+[("y",i) for i in range(n-1) if i!=r]
    deriv=[]
    for typ,i in params:
        if typ=="y":
            d=(idx==i).astype(int)
        else:
            d=(idx==i-1).astype(int) if i else np.zeros(len(idx),int)
            d-=A@((I==i)&(J==0)).astype(int)
        deriv.append(d)
    C=np.array(deriv).T.copy()
    assert (C>=0).all()
    def instance(vals):
        W,M,G=list(loww),list(lowm),list(lowg)
        Z=S.copy()
        for z,(typ,i) in zip(vals,params):
            if typ=="y": G[i]+=z
            else:
                W[i]+=z; M[0]+=z; Z[:,i,0]+=z
                if i: G[i-1]+=z
        return tuple(W),tuple(M),tuple(G),Z
    cache=[]
    def record(D):
        D=np.array(D,dtype=int)
        assert not any(F@D) and not any(np.array_equal(D,v) for v in V)
        demand=A@D-b
        cache.append((D,demand))
        return demand
    for a0,b0 in product(range(-2,3),repeat=2):
        if (a0,b0) not in ((0,0),(0,1),(1,0)):
            record(a0*V[1]+b0*V[2])
    visited=set()
    INF=-1
    def box(U):
        if U in visited: return
        clock()
        visited.add(U); st["boxes"]+=1
        uv=np.array(U)
        fin=np.maximum(uv,0)
        free=(uv==INF).astype(int)
        growing=C@free
        slack=C@fin
        fits=lambda demand: bool(np.all((demand<=slack)|(growing>0)))
        avail=[dem for _,dem in cache if fits(dem)]
        dem=None
        if avail:
            dem=min(avail,key=lambda z:(sum(z>0),sum(np.maximum(z,0))))
        if dem is None:
            probe=np.where(uv==0,0,1)
            W,M,G,Z=instance(probe)
            extra=find(W,M,G,Z,Z[0],1)
            if extra is not None:
                dem=record((np.array(extra)-Z[0])[I,J])
                assert fits(dem)
        if dem is None:
            outside=hull(n,k,F,A,b+slack,V,growing==0)
            if outside is None:
                st["exact triangle envelopes"]+=1
                return
            q,D,sep=outside
            need=A@D-q*(b+slack)
            f=max([0]+[max(0,ceil(Q(int(x),q*int(y)))) for x,y in zip(need,growing) if y])
            vals=fin+f*free
            W,M,G,Z=instance(vals)
            assert (A@D<=q*(b+C@vals)).all()
            extra=find(W,M,G,Z,Z[0],2)
            if extra is None: extra=find(W,M,G,Z,None,None)
            if extra is None:
                scaled=q*Z[0].astype(object)
                scaled[I,J]+=D
                assert (scaled>=0).all()
                print("COUNTEREXAMPLE",name,"interface",r+1,"discard",e,"triple",boundary(W,M,G),
                      "three base arrays",Z.tolist(),"q",q,"scaled tableau",scaled.tolist(),
                      "pivot and separator",sep,"lower bound",(q+1)*(q+2)//2+1,flush=True)
                raise SystemExit
            dem=record((np.array(extra)-Z[0])[I,J])
            assert fits(dem)
        # To forbid this integral extra, one inequality must have C_i x <= dem_i-1.
        # Cover that downset by its maximal coordinate boxes, keeping other caps.
        if not np.any(dem>0):
            st["fourth at minimum"]+=1
            return
        sub=set()
        for l in np.flatnonzero(dem>0):
            idxs=np.flatnonzero(C[l])
            assert len(idxs)
            budget=int(dem[l])-1
            bounds=[budget//int(C[l,p]) if U[p]==INF else min(U[p],budget//int(C[l,p])) for p in idxs]
            def distribute(j,left,nums):
                if j==len(idxs):
                    if any(z<cap and left>=int(C[l,p]) for z,cap,p in zip(nums,bounds,idxs)): return
                    val=list(U)
                    for p,z in zip(idxs,nums): val[p]=z
                    sub.add(tuple(val))
                    return
                p=idxs[j]; rate=int(C[l,p])
                for z in range(min(bounds[j],left//rate)+1):
                    distribute(j+1,left-rate*z,nums+[z])
            distribute(0,budget,[])
        # Dominance reduction is local and exact; every descendant has a stricter cap.
        maxboxes=[]
        for a in sorted(sub,key=lambda z:(-z.count(INF),-sum(i for i in z if i>=0))):
            if not any(all(y==INF or (x!=INF and x<=y) for x,y in zip(a,bx)) for bx in maxboxes):
                maxboxes.append(a)
        for a in maxboxes:
            assert a!=U
            box(a)
    box((INF,)*len(params))

def audit(name,B):
    w,m,g=profile(B); n,k=len(w),len(m)
    arr=[]
    for _ in range(5):
        x=find(w,m,g,arr)
        if x is None: break
        arr.append(x)
    assert len(arr)==4
    X=np.array(arr)
    P=X.cumsum(axis=-1)
    forms=P[:,1:,:]-np.pad(P[:,:-1,:-1],((0,0),(0,0),(1,0)))
    st=Counter()
    for r in range(n-1):
        K=forms[:,r,0]
        L=forms[:,r,1:].max(axis=1)
        T=max(0,int(max(L-K)))
        for t in range(T+1):
            # For a horizontal Pieri translate h_r = a_(r+1) + max(K,L-a_r).
            ht=np.maximum(K,L-t)
            e=int(ht.argmax()); h=int(ht[e])-1
            if any(ht[i]>h for i in range(4) if i!=e): continue
            Y=np.delete(X,e,axis=0).reshape(3,-1)
            if minor(Y[1]-Y[0],Y[2]-Y[0]) is None: continue
            st["parameter regions"]+=1
            explore(name,w,m,g,X,r,e,t,t==T,h,st)
    tot.update(st)
    print("CLOSED all horizontal Pieri sizes, distributions and gap expansions",name,dict(st),flush=True)

near=((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2))
base=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))
other=tuple(add(a,b) for a,b in zip(base,trans(((6,1),(5,2),(8,5,1)))))
try:
    for label,B in (("near'",trans(near)),("near",near),("other'",trans(other)),("other",other)):
        for i,D in enumerate(orientations(B)):
            clock()
            audit(label+":"+str(i),D)
except Budget:
    print("budget; only printed CLOSED orientations exhaustive")
print("completed totals",dict(tot),"exact plane masks",len(plane_cache))
```
