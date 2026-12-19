```python
from math import comb
from functools import lru_cache
from collections import Counter
from itertools import product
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
@lru_cache(None)
def mindeg(n,o):
    dp=[0]+[1000]*n
    for k in o:
        for j in range(n,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
    return dp[n]
def profiles(n,m):
    ans=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2):continue
            if any(mindeg(n-h,o)>m-2 for h in p):continue
            ans.append((p,o))
    return ans
def score(N,h,H):
    if h<2:return 0
    f={2:4,3:3,4:0}.get(h,4*(4-h)) if H else 3-h
    if 2*h<=N+1:return f
    d=N-h;rhs=4*N if H else 3
    lo=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    return f-(lo-rhs if d<=(2 if H else 0) or lo>rhs else 0)
def inputs(a,b):
    P,Q=profiles(a,b),profiles(b,a)
    ty=[(0,1,1)]
    for n,z in ((a,0),(b,1)):
        for k in range(1,n+1):
            ty.append((1,0,k) if z else (1,k,0))
            if k>1:ty.append((0,1,k) if z else (0,k,1))
    idx={v:i for i,v in enumerate(ty)}
    def hist(G,z):
        A=np.zeros((len(G),len(ty)),np.int64)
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
                    for x in range(min(i,r)+1) for y in range(min(j,u)+1)) for e,r,u in ty])
        bound.append(C(a,i)*C(b,j)*(4*N if H else 3))
    M=np.array(cols,dtype=np.int64).T
    X,Y,K=A@M,B@M,a*b*M[0]-bound
    ii=np.arange(len(P));jj=np.arange(len(Q))
    while len(ii) and len(jj):
        old=(len(ii),len(jj))
        ii=ii[np.all(X[ii]+Y[jj].max(axis=0)+K>=0,axis=1)]
        if len(ii):jj=jj[np.all(Y[jj]+X[ii].max(axis=0)+K>=0,axis=1)]
        if old==(len(ii),len(jj)):break
    ac=np.flatnonzero(X[ii].min(axis=0)+Y[jj].min(axis=0)+K<0)
    sel=np.sum(X[ii[::max(1,len(ii)//32)],None,:]+Y[None,jj[::max(1,len(jj)//32)],:]+K<0,axis=(0,1))
    ac=ac[np.argsort(-sel[ac],kind="stable")]
    oe=np.array([sum(o) for _,o in Q]);pm=np.array([p[0] for p,_ in Q])
    out=[]
    for i in ii:
        js=jj[oe[jj]+sum(P[i][1])<=a*b]
        if P[i][0][0]==1:js=js[pm[js]>1]
        for k in range(0,len(ac),12):
            if not len(js):break
            ix=ac[k:k+12]
            js=js[np.all(Y[np.ix_(js,ix)]>=-K[ix]-X[i,ix],axis=1)]
        out.extend((int(i),int(j)) for j in js)
    S=np.array(out)
    H=A[S[:,0]]+B[S[:,1]];H[:,0]+=a*b
    Z=np.array(ty); W=np.ones(len(S),bool)
    palette={8:((4,0,3),(20,0,9),(2,1,0)),
             9:((4,0,3),(11,0,7),(10,7,0),(7,0,9),(0,127,138),(2,1,0))}
    for v in palette[a]:
        d=v[0]+a*v[1]+b*v[2];s=Z@v;m=np.max(np.where(Z!=0,v,0),axis=1)
        W&=~((H@(3*s>2*d).astype(np.int64)==0)&(9*(H@(s*s-np.maximum(0,2*m-s)**2))<12*d*d))
    assert int(W.sum())=={8:539,9:10244}[a]
    return P,Q,out,W

# Send the line G consisting of p and h focus-color points to infinity.
# All m opposite-color points are finite and noncollinear. Add a uniform
# t-subset of the f=n-h other focus points. Every sample then needs at
# least 2*floor((m+t)/2) directions. No order has been fixed.
#
# Unmarked lines are the full determined lines disjoint from G. Their
# finite focus / opposite cardinalities are (k,1), (1,k), or (1,1).
# In particular each contains both colors. The f finite focus points each
# see exactly h distinct opposite points in the h marked focus directions.
# Thus the unmarked lines consume exactly f*(m-h) cross-color pairs.
@lru_cache(None)
def splits(hist,cap,maxsize):
    # All submultisets whose total size is at most cap and all sizes <=maxsize.
    if not hist:return ((),)
    z,h=hist[0]
    return tuple((k,)+u for k in range(min(h,cap//z) + 1 if z<=maxsize else 1)
                 for u in splits(hist[1:],cap-z*k,maxsize))
@lru_cache(None)
def focus_splits(p,o,h):
    f=sum(p)-h
    hist=tuple(sorted(Counter(o).items()))
    vals=[]
    for ur in product(*(range(v+1) if k<=f else (0,) for k,v in hist)):
        # Each line meeting the group contributes its k-1 exterior
        # focus points, once for each cross pair with the group.
        if sum((k-1)*(v-x) for (k,v),x in zip(hist,ur))!=h*f:continue
        vals.append(tuple((k,x) for (k,_),x in zip(hist,ur) if x))
    return vals

def sweep(p,o,q,v):
    n,m=sum(p),sum(q)
    if max(q+v)==m:return None
    ordinary=n*m-sum(o)-sum(v)
    for h in set(p):
        f=n-h
        if f>4 or not f:continue
        other=list(p);other.remove(h)
        opp=tuple(sorted(Counter(v).items()));valid=False
        for R in focus_splits(p,o,h):
            avail=f*(m-h)-sum(k*x for k,x in R)
            if avail<2*f:continue
            for bs in splits(opp,avail,m-h):
                # Each of the f finite owners owns at least one blue-majority line;
                # the h owners at infinity each own at least one as well.
                nb=sum(bs)
                if not f<=nb<=len(v)-h:continue
                N=avail-sum(k*x for (k,c),x in zip(opp,bs))
                if not 0<=N<=ordinary:continue
                for t in range(f+1):
                    D=C(f,t)
                    # Marked direction i is always counted in this upper bound.
                    # p is always counted if the opposite pencil has a nonsingleton
                    # group; if not, bound its probability by the sum of probabilities
                    # of sampling >=2 from each other focus pencil group.
                    pv=D if max(q)>1 else min(D,sum(D-C(f-z,t)-z*C(f-z,t-1) for z in other))
                    up=(h+nb)*D+pv+N*(D-C(f-1,t))
                    up+=sum(x*(D-C(f-k,t)) for k,x in R)
                    if up<2*((m+t)//2)*D:break
                else:
                    valid=True;break
            if valid:break
        if not valid:return (h,f,p,o)
    return None

for a,b in ((8,11),(9,10)):
    P,Q,S,W=inputs(a,b)
    red={};blue={};why=Counter()
    for (i,j),w in zip(S,W):
        if not w:continue
        r=sweep(*P[i],*Q[j]);u=sweep(*Q[j],*P[i])
        if r:red[i,j]=r
        if u:blue[i,j]=u
        if r or u:why[(bool(r),bool(u))]+=1
    print((a,b),"joint direction count rejects among BMY passes",dict(why),
          "remain",int(W.sum())-len(red.keys()|blue.keys()),flush=True)
    for name,lst in (("red",red),("blue",blue)):
        print(name,"by size at infinity",dict(Counter(r[0] for r in lst.values())),
              "examples",[(k,P[k[0]],Q[k[1]]) for k in list(lst)[:2]],flush=True)
    if a==9:
        key=((7,1,1),(2,)*15)
        print("7 red marked, unmarked red-red secant: rejected / BMY-passing",
              sum(P[i]==key for i,j in red),
              sum(P[i]==key and w for (i,j),w in zip(S,W)),flush=True)
```
