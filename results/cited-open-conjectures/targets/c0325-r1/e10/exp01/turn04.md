```python
from math import comb, gcd
from functools import lru_cache
from itertools import product, combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from time import monotonic

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def parts(n,h):
    if not n: return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))
@lru_cache(None)
def sec(n,h):
    if not n: return ((),)
    return tuple((k,)+q for k in range(2,h+1) if C(k,2)<=n for q in sec(n-C(k,2),k))
def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2): continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2): continue
            for h in set(p):
                d=n-h; dp=[0]+[1000]*d
                for k in o:
                    for j in range(d,k-2,-1): dp[j]=min(dp[j],dp[j-k+1]+1)
                if dp[d]>m-2: break
            else: out.append((p,o))
    return out

def hist(a,b,P,Q):
    ty=[(0,1,1)]
    for n,z in ((a,0),(b,1)):
        for k in range(1,n+1):
            ty.append((1,0,k) if z else (1,k,0))
            if k>1: ty.append((0,1,k) if z else (0,k,1))
    idx={v:i for i,v in enumerate(ty)}
    def one(S,z):
        A=np.zeros((len(S),len(ty)),np.int64)
        for i,(p,o) in enumerate(S):
            for k in p: A[i,idx[(1,0,k) if z else (1,k,0)]]+=1
            for k in o: A[i,idx[(0,1,k) if z else (0,k,1)]]+=1
            A[i,0]=-sum(o)
        return A
    return ty,one(P,0),one(Q,1)

def score(N,h,H):
    if h<2:return 0
    f=({2:4,3:3,4:0}.get(h,4*(4-h))) if H else 3-h
    if 2*h<=N+1:return f
    d=N-h; rhs=4*N if H else 3
    low=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    return f-(low-rhs if d<=(2 if H else 0) or low>rhs else 0)

def screen(a,b,P,Q,ty,A,B):
    cols=[]; bound=[]
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3):continue
        sc=[score(N,h,H) for h in range(N+1)]
        col=[]
        for e,r,u in ty:
            col.append(sum(C(r,x)*C(a-r,i-x)*C(u,y)*C(b-u,j-y)*sc[e*s+x+y]
                           for x in range(min(i,r)+1) for y in range(min(j,u)+1)))
        cols.append(col);bound.append(C(a,i)*C(b,j)*(4*N if H else 3))
    M=np.array(cols,dtype=np.int64).T
    X,Y,K=A@M,B@M,a*b*M[0]-bound
    ii=np.arange(len(P));jj=np.arange(len(Q))
    while len(ii) and len(jj):
        old=(len(ii),len(jj))
        ii=ii[np.all(X[ii]+Y[jj].max(axis=0)+K>=0,axis=1)]
        if len(ii):jj=jj[np.all(Y[jj]+X[ii].max(axis=0)+K>=0,axis=1)]
        if old==(len(ii),len(jj)):break
    if not len(ii) or not len(jj):return np.empty((0,2),np.int32)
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
        ans.extend((i,j) for j in js)
    return np.array(ans,dtype=np.int32).reshape(-1,2)

def weighted(a,b,ty,H,target):
    T=np.array([1,a,b],np.int64); Z=np.array(ty,np.int64); H=H.astype(np.int64)
    keep=np.ones(len(H),bool); certs={}
    rays=[(4,0,3),(32,0,21),(15,0,11),(11,0,7),(20,0,9),(10,7,0),
          (7,0,9),(37,0,30),(26,0,19),(15,0,8),(0,127,138)]
    # Search entire coordinate edges at coarse integral resolutions first.
    for h in range(1,81):
        for k in range(h+1):
            if gcd(h,k)==1:
                for i,j in ((k,h),(h,k)):
                    rays.extend(((0,i,j),(i,0,j),(i,j,0)))
    # Rational triangular grids in total-weight coordinates (not per-line).
    for L in (20,50,100,200):
        for x in range(L//3+1):
            for y in range(1,L-x):
                rays.append((a*b*x,b*y,a*(L-x-y)))
    for k in range(0,len(rays),96):
        I=np.flatnonzero(keep); V=np.array(rays[k:k+96],np.int64).T
        D=T@V
        ok0=np.all(3*V<=D,axis=0)
        V=V[:,ok0]; D=D[ok0]
        if not len(D):continue
        s=Z@V
        m=np.maximum.reduce([np.where(Z[:,i,None]!=0,V[i],0) for i in range(3)])
        F=s*s-np.maximum(0,2*m-s)**2
        ok=(H[I]@(3*s>2*D).astype(np.int64)==0)&(9*(H[I]@F)<12*D**2)
        hit=ok.any(axis=1)
        if hit.any():
            for i,j in zip(I[hit],ok[hit].argmax(axis=1)):
                certs[int(i)]=tuple(map(int,V[:,j]))
            keep[I[hit]]=False
            if len(certs)==target: break
    return keep,certs

def possible(p,o,m,limit=22000):
    n=sum(p); gs=tuple(g for g,h in enumerate(p) for _ in range(h))
    cnt=Counter(o)
    sets={k:[u for u in combinations(range(n),k) if len({gs[i] for i in u})==k] for k in cnt}
    if any(len(sets[k])<v for k,v in cnt.items()):return False
    # Anchor one largest secant. Cases are its orbits under the full pencil stabilizer.
    L=max(o); reps={}
    for u in sets[L]:
        key=tuple(sorted(p[gs[i]] for i in u))
        reps.setdefault(key,u)
    pool=IDPool()
    ids={u:pool.id(u) for vs in sets.values() for u in vs}
    clauses=[]
    def card(fun,v,k):
        clauses.extend(fun(lits=v,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    bypair={u:[] for u in combinations(range(n),2) if gs[u[0]]!=gs[u[1]]}
    bypt=[[] for i in range(n)]
    for u,v in ids.items():
        for pair in combinations(u,2): bypair[pair].append(v)
        for i in u:bypt[i].append(v)
    for k in cnt:
        if k!=2:card(CardEnc.equals,[ids[u] for u in sets[k]],cnt[k])
    for vs in bypair.values():
        if not vs:return False
        card(CardEnc.equals,vs,1)
    for vs in bypt:
        if len(vs)>m-2:card(CardEnc.atmost,vs,m-2)
    unsure=False
    with Solver(name="cadical195",bootstrap_with=clauses) as so:
        for u in reps.values():
            so.conf_budget(limit)
            res=so.solve_limited(assumptions=[ids[u]])
            if res:return True
            if res is None:unsure=True
    return None if unsure else False

for a,b,target in [(8,11,26),(9,10,558)]:
    start=monotonic()
    P,Q=profiles(a,b),profiles(b,a)
    ty,A,B=hist(a,b,P,Q); S=screen(a,b,P,Q,ty,A,B)
    H=A[S[:,0]]+B[S[:,1]];H[:,0]+=a*b
    W,certs=weighted(a,b,ty,H,target)
    print("BMY strict certificates independently recovered",a,b,len(certs),"of",target,
          "distinct witness rays",len(set(certs.values())),flush=True)
    truth=[]
    for col,G,m in ((0,P,b),(1,Q,a)):
        d={}
        for i in sorted(set(map(int,S[:,col]))):
            d[i]=possible(*G[i],m,limit=3500)
        truth.append(d)
        print("color",col,"one-color SAT/UNSAT/undecided",Counter(map(str,d.values())),
              "seconds",round(monotonic()-start,1),flush=True)
    U=np.array([all(truth[c][int(x)] is not False for c,x in enumerate(z)) for z in S])
    proven=np.array([all(truth[c][int(x)] is True for c,x in enumerate(z)) for z in S])
    print("both one-color structures possible incl undecided:",sum(U),
          "of which BMY excludes",sum(U&~W),"both one-color SAT",sum(proven),
          "of which BMY excludes",sum(proven&~W),flush=True)
    rem=S[U&W]
    print("remaining including undecided",len(rem),"distinct IDs",*(len(set(rem[:,c])) for c in range(2)))
    print("top pencil pair shapes",Counter((P[i][0],Q[j][0]) for i,j in rem).most_common(8),flush=True)
    if a==8 or len(rem)<=400:
        # Encode surviving labeled profile-index pairs; three-byte packing is injective here.
        import base64,zlib
        blob=b"".join(((int(i)<<12)|int(j)).to_bytes(3,"little") for i,j in rem)
        print("packed candidates",base64.b85encode(zlib.compress(blob,9)).decode(),flush=True)
```
