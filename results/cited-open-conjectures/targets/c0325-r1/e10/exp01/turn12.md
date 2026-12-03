```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd
import numpy as np

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def parts(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))

@lru_cache(None)
def sec(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(2,h+1) if C(k,2)<=n for q in sec(n-C(k,2),k))

def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2):continue
            if any(mininc(n-h,o)>m-2 for h in p):continue
            out.append((p,o))
    return out

@lru_cache(None)
def mininc(d,o):
    dp=[0]+[1000]*d
    for k in o:
        for j in range(d,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
    return dp[d]

def score(N,h,H):
    if h<2:return 0
    f={2:4,3:3,4:0}.get(h,4*(4-h)) if H else 3-h
    if 2*h<=N+1:return f
    d=N-h;rhs=4*N if H else 3
    lo=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    return f-(lo-rhs if d<=(2 if H else 0) or lo>rhs else 0)

def inputs(a,b):
    P,Q=profiles(a,b),profiles(b,a)
    types=[(0,1,1)]
    for n,z in ((a,0),(b,1)):
        for k in range(1,n+1):
            types.append((1,0,k) if z else (1,k,0))
            if k>1:types.append((0,1,k) if z else (0,k,1))
    idx={v:i for i,v in enumerate(types)}
    def hist(G,z):
        A=np.zeros((len(G),len(types)),np.int64)
        for i,(p,o) in enumerate(G):
            for k in p:A[i,idx[(1,0,k) if z else (1,k,0)]]+=1
            for k in o:A[i,idx[(0,1,k) if z else (0,k,1)]]+=1
            A[i,0]=-sum(o)
        return A
    A,B=hist(P,0),hist(Q,1)
    cols=[]; bound=[]
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3):continue
        sc=[score(N,h,H) for h in range(N+1)]
        cols.append([sum(C(r,x)*C(a-r,i-x)*C(u,y)*C(b-u,j-y)*sc[e*s+x+y]
                    for x in range(min(i,r)+1) for y in range(min(j,u)+1)) for e,r,u in types])
        bound.append(C(a,i)*C(b,j)*(4*N if H else 3))
    M=np.array(cols,dtype=np.int64).T
    X,Y,K=A@M,B@M,a*b*M[0]-bound
    ii=np.arange(len(P));jj=np.arange(len(Q))
    while len(ii) and len(jj):
        old=(len(ii),len(jj))
        ii=ii[np.all(X[ii]+Y[jj].max(axis=0)+K>=0,axis=1)]
        if len(ii):jj=jj[np.all(Y[jj]+X[ii].max(axis=0)+K>=0,axis=1)]
        if old==(len(ii),len(jj)):break
    assert len(ii) and len(jj)
    active=np.flatnonzero(X[ii].min(axis=0)+Y[jj].min(axis=0)+K<0)
    sel=np.sum(X[ii[::max(1,len(ii)//32)],None,:]+Y[None,jj[::max(1,len(jj)//32)],:]+K<0,axis=(0,1))
    active=active[np.argsort(-sel[active],kind="stable")]
    oe=np.array([sum(o) for _,o in Q]);pm=np.array([p[0] for p,_ in Q])
    ans=[]
    for i in ii:
        js=jj[oe[jj]+sum(P[i][1])<=a*b]
        if P[i][0][0]==1:js=js[pm[js]>1]
        for k in range(0,len(active),12):
            if not len(js):break
            ix=active[k:k+12]
            js=js[np.all(Y[np.ix_(js,ix)]>=-K[ix]-X[i,ix],axis=1)]
        ans.extend((int(i),int(j)) for j in js)
    S=np.array(ans)
    H=A[S[:,0]]+B[S[:,1]];H[:,0]+=a*b
    assert (H>=0).all()
    active=H.any(axis=0)
    return P,Q,ans,np.array(types)[active],np.ascontiguousarray(H[:,active])

def edge_diagnostics(a,b,Z,H):
    T=np.array([1,a,b],np.int64)
    def coeff(v):
        s=Z@v
        m=np.max(np.where(Z!=0,v,0),axis=1)
        return s*s-np.maximum(0,2*m-s)**2
    def allowed(v):
        d=T@v
        if 3*max(v)>d:return np.zeros(len(H),bool)
        return H@(3*(Z@v)>2*d).astype(np.int64)==0
    uniform=H@coeff(np.ones(3,np.int64))
    assert allowed(np.ones(3,np.int64)).all()
    masks=[9*uniform<12*int(T.sum())**2]
    # On a coordinate edge all cap constraints and dominance walls are
    # homogeneous linear forms in the two remaining ray components.
    walls=[T-3*r for r in np.eye(3,dtype=np.int64)]+[2*T-3*z for z in Z]
    for z in Z:
        for k in np.flatnonzero(z):walls.append(2*np.eye(3,dtype=np.int64)[k]-z)
    for zero in range(3):
        i,j=[l for l in range(3) if l!=zero]
        rays={(1,0),(0,1)}
        for w in walls:
            if w[i]*w[j]<0:
                u,v=abs(int(w[j])),abs(int(w[i]))
                g=gcd(u,v);rays.add((u//g,v//g))
        L=[]
        for u,v in sorted(rays,key=lambda z:F(z[1],sum(z))):
            x=np.zeros(3,np.int64);x[i]=u;x[j]=v;L.append(x)
        fail=np.zeros(len(H),bool)
        for x in L:
            fail|=allowed(x)&(9*(H@coeff(x))<12*(T@x)**2)
        for u,v in zip(L,L[1:]):
            cu,cv=coeff(u),coeff(v)
            mid=coeff(u+v)-cu-cv
            assert np.all(mid%2==0)
            g,h,jj=H@cu,H@cv,H@(mid//2)
            c,d=T@u,T@v
            left=c*h-d*jj;right=d*g-c*jj
            fail|=(allowed(u+v)&(left>0)&(right>0)&
                   (9*(g*h-jj*jj)<12*(c*left+d*right)))
        masks.append(fail)
    print("BMY equality-weight / p=0 / R=0 / B=0 strict exclusions:",
          *(int(x.sum()) for x in masks))
    print("exclusive membership patterns (equal,p=0,R=0,B=0):",
          sorted(Counter(tuple(map(int,z)) for z in zip(*masks)).items()))
    union=np.logical_or.reduce(masks)
    print("excluded even after forbidding every two-block test except one color plus p:",
          int((masks[2]|masks[3]).sum()),"additional from mixing red and blue:",
          int((union&~(masks[2]|masks[3])).sum()))
    assert int(union.sum())=={8:26,9:558}[a]
    return ~union

@lru_cache(None)
def resources(v,capacity):
    # Upper bounds on number of owned lines and number of pairs they cover.
    if capacity<0:return (-1,-1)
    N=[0]*(capacity+1);pairs=N.copy()
    for k in v:
        for j in range(capacity,k-1,-1):
            N[j]=max(N[j],1+N[j-k])
            pairs[j]=max(pairs[j],C(k,2)+pairs[j-k])
    return N[-1],pairs[-1]

@lru_cache(None)
def tight_grid(u,v,h,E,m):
    # u,v>=2; with h+E=u+v-1, every monotone path has all
    # nonvertical slopes. A swap around a unit square forces equal
    # adjacent gaps, so a shear and scales normalize both columns.
    B=[(0,i) for i in range(u)]+[(1,j) for j in range(v)]
    mult=Counter(j-i for i in range(u) for j in range(v))
    single=sorted(s for s,k in mult.items() if k==1)
    for M in combinations(single,E):
        marked=set(mult)-set(M)
        assert len(marked)==h
        for d in M:
            i0=next(i for i in range(u) if i+d in range(v))
            A=[Counter(F(y-i0-e*x,d-e) for x,y in B) for e in marked]
            # Every marked line through this finite red owner must contain
            # exactly one blue. At most m-u-v of them can miss both columns.
            outer=m-u-v
            if h<=outer:continue
            ts=set().union(*(set(row) for row in A))-{0,1}
            if not any(all(row[t]<=1 for row in A) and
                       sum(row[t] for row in A)>=h-outer for t in ts):break
        else:return True
    return False

def direction_test(P,Q):
    p,o=P;q,v=Q;n,m=sum(p),sum(q)
    if max(q+v)==m:return None
    grids=list(combinations(q,2))
    for h in set(p):
        # Send p and this pencil group to infinity. Every remaining
        # focus point needs one distinct opposite point in each marked
        # direction, as well as enough incident secants to cover its
        # own color. The unmarked secants it owns use disjoint points.
        other=list(p);other.remove(h)
        res=[resources(v,m-max(h,mininc(n-z,o))) for z in other for _ in range(z)]
        if any(e<1 for e,_ in res):return "no owner capacity"
        ne=min(len(v)-h,sum(e for e,_ in res))
        if ne+h+int(q[0]>=2)<2*(m//2):return "direction count"
        demand=0
        for u,w in grids:
            # Nested disjoint monotone paths in the u-by-w difference
            # table have lengths u+w-1,u+w-3,... . Each path has distinct
            # slopes, at most h marked. Each unmarked cell consumes a
            # different unmarked line in this grid.
            need=sum(max(0,u+w-1-2*i-h) for i in range(min(u,w)))
            demand+=need
            limit=min(ne,sum(min(e,u,w) for e,_ in res))
            if need>limit:return "disjoint monotone paths"
            if min(u,w)>=2 and u+w-1==h+limit:
                if not tight_grid(u,w,h,limit,m):return "tight slope grid"
        if demand>min(sum(C(k,2) for k in v)-h,sum(d for _,d in res)):
            return "total unmarked pairs"
    return None

for a,b in ((8,11),(9,10)):
    print("BLOCK SIZES",a,b,flush=True)
    P,Q,S,Z,H=inputs(a,b)
    W=edge_diagnostics(a,b,Z,H)
    reject=Counter(); und=0
    for (i,j),w in zip(S,W):
        f=direction_test(P[i],Q[j]) or direction_test(Q[j],P[i])
        if f:reject[(f,"BMY passes" if w else "BMY fails")]+=1
        elif w:und+=1
    print("whole-profile coupled owner/sweep necessary tests (no orders fixed):",
          dict(sorted(reject.items())),"BMY survivors not excluded:",und,flush=True)
```
