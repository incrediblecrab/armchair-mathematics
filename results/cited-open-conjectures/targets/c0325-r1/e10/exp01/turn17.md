```python
from math import comb, gcd
from functools import lru_cache
from itertools import product
from collections import Counter
from fractions import Fraction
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
def mindeg(d,o):
    dp=[0]+[1000]*d
    for k in o:
        for j in range(d,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
    return dp[d]

def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2):continue
            if all(mindeg(n-h,o)<=m-2 for h in p):out.append((p,o))
    return out

def raw(N,h,H):
    if h<2:return 0
    f={2:4,3:3,4:0}.get(h,4*(4-h)) if H else 3-h
    if 2*h<=N+1:return f
    d=N-h; rhs=4*N if H else 3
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
        sc=[raw(N,h,H) for h in range(N+1)]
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
    ss=np.sum(X[ii[::max(1,len(ii)//32)],None,:]+Y[None,jj[::max(1,len(jj)//32)],:]+K<0,axis=(0,1))
    ac=ac[np.argsort(-ss[ac],kind="stable")]
    oe=np.array([sum(o) for _,o in Q]);pm=np.array([p[0] for p,_ in Q])
    rows=[]
    for i in ii:
        js=jj[oe[jj]+sum(P[i][1])<=a*b]
        if P[i][0][0]==1:js=js[pm[js]>1]
        for k in range(0,len(ac),12):
            if not len(js):break
            ix=ac[k:k+12]
            js=js[np.all(Y[np.ix_(js,ix)]>=-K[ix]-X[i,ix],axis=1)]
        rows.extend((int(i),int(j)) for j in js)
    S=np.array(rows)
    H=A[S[:,0]]+B[S[:,1]];H[:,0]+=a*b
    active=H.any(axis=0)
    return P,Q,rows,np.array(ty)[active],np.ascontiguousarray(H[:,active])

def compact(a,b):
    P,Q,S,Z,H=inputs(a,b)
    T=(1,a,b)
    old={8:((4,0,3),(20,0,9),(2,1,0)),
         9:((4,0,3),(11,0,7),(10,7,0),(7,0,9),(0,127,138),(2,1,0))}[a]
    def hit(H,v):
        d=sum(t*x for t,x in zip(T,v))
        if 3*max(v)>d:return np.zeros(len(H),bool)
        s=Z@v;m=np.max(np.where(Z!=0,v,0),axis=1)
        return (H@(3*s>2*d).astype(np.int64)==0)&(9*(H@(s*s-np.maximum(0,2*m-s)**2))<12*d*d)
    bad=np.logical_or.reduce([hit(H,v) for v in old])
    assert int(bad.sum())=={8:26,9:558}[a]
    G=H[bad]; target=(1<<len(G))-1
    def asmask(ok):
        return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
    choices={}
    for k in range(1,33):
        for j in range(k+1):
            if gcd(j,k)>1:continue
            for u,v in ((k,j),(j,k)):
                for ray in ((u,v,0),(u,0,v),(0,u,v)):
                    mask=asmask(hit(G,ray))
                    if mask and mask not in choices:choices[mask]=ray
    def cover(B):
        opts=[m for m,v in choices.items() if max(v)<=B]
        opts.sort(key=int.bit_count,reverse=True)
        M=[]
        for m in opts:
            if all(m&~n for n in M):M.append(m)
        byrow=[[m for m in M if (m>>j)&1] for j in range(len(G))]
        if not all(byrow):return None
        order=sorted(range(len(G)),key=lambda i:len(byrow[i]))
        @lru_cache(None)
        def search(todo,depth):
            if not todo:return ()
            if not depth:return None
            j=next(i for i in order if todo>>i&1)
            for m in byrow[j]:
                tail=search(todo&~m,depth-1)
                if tail is not None:return (choices[m],)+tail
            return None
        return next(v for d in range(1,12) if (v:=search(target,d)) is not None)
    allbest=cover(32)
    assert allbest
    best=next(v for B in range(1,33) if (v:=cover(B)) and len(v)==len(allbest))
    def certify(V):
        assigned=np.zeros(len(H),bool);counts=[]
        for v in V:
            new=hit(H,v)&~assigned
            counts.append(int(new.sum()));assigned|=new
        return np.array_equal(assigned,bad),counts
    ok,count=certify(best);assert ok
    print((a,b),"small integer edge rays",best,"first-hit counts",count,flush=True)
    # Strictly interior certificates: interpolate all edge weights with equal
    # weights, using the SAME rational interpolation parameter for every profile.
    for den in (2,4,8,16,32,64,128,256,512,1024,2048):
        rays=[]
        for v in best:
            d=sum(t*x for t,x in zip(T,v))
            w=tuple(20*(den-1)*x+d for x in v)
            g=gcd(*w);rays.append(tuple(x//g for x in w))
        ok,counts=certify(rays)
        if ok:
            print("all-positive, uniform interpolation 1/"+str(den),
                  "rays",rays,"first-hit counts",counts,flush=True)
            break
    else:raise AssertionError("no interior palette")
    if a==9:
        edge=hit(H,(0,1,1))
        only=bad&~np.logical_or.reduce([hit(H,v) for v in old if v[0]])
        assert np.all(~only|edge)
        for z in np.flatnonzero(only):
            i,j=S[z];v=(0,1,1)
            s=Z@v;m=np.max(np.where(Z!=0,v,0),axis=1)
            val=Fraction(9*int(H[z]@(s*s-np.maximum(0,2*m-s)**2)),19**2)
            print("needs both colors; IDs",i,j,"red",P[i],"blue",Q[j],
                  "score at (0,3/19,3/19)",str(val))
for a,b in ((8,11),(9,10)):compact(a,b)
```
