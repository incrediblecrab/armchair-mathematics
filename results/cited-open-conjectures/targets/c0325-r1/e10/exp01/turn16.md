```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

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
def deg(d,o):
    dp=[0]+[1000]*d
    for k in o:
        for i in range(d,k-2,-1):dp[i]=min(dp[i],1+dp[i-k+1])
    return dp[d]
def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2):continue
            if all(deg(n-h,o)<=m-2 for h in p):out.append((p,o))
    return out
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
    ss=np.sum(X[ii[::max(1,len(ii)//32)],None,:]+Y[None,jj[::max(1,len(jj)//32)],:]+K<0,axis=(0,1))
    ac=ac[np.argsort(-ss[ac],kind="stable")]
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

# Only three elementary one-color inequalities; no SAT or orientation test.
@lru_cache(None)
def cuts(p,o,m):
    g=len(p)
    for s in range(1,g+1):
        need=sum(C(max(0,k-g+s),2) for k in o)
        if need>sum(x*y for x,y in combinations(p[-s:],2)):return "group pairs"
    k=max(o)
    second=sorted(o,reverse=True)[1]
    sigs=set(tuple(sorted(p[i] for i in J)) for J in combinations(range(g),k))
    passes_degree=False
    for sig in sigs:
        cnt=Counter(p); sel=Counter(sig)
        if any((cnt[h]-sel[h] and k>m-2) or (sel[h] and h>1 and k-1>m-2)
               for h in cnt):continue
        passes_degree=True
        exterior_groups=g-sel[1]
        if second<=exterior_groups+1:return None
    return "second secant" if passes_degree else "exterior point degree"

def owner(p,o,q,v,budget):
    a=sum(p);b=sum(q);piv=a+b
    pool=IDPool();clauses=[];mixed=defaultdict(list);pencil=[];selected=[]
    def card(V,k,exact):
        if exact and len(V)<k:clauses.append([]);return
        if not exact and len(V)<=k:return
        if exact and k==len(V):clauses.extend([x] for x in V);return
        if k==1 and len(V)<=8:
            if exact:clauses.append(V)
            clauses.extend([-x,-y] for x,y in combinations(V,2));return
        f=CardEnc.equals if exact else CardEnc.atmost
        clauses.extend(f(lits=V,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for c,(pm,om,m,offset) in enumerate(((p,o,b,0),(q,v,a,a))):
        tag=[g for g,h in enumerate(pm) for _ in range(h)]
        for g in range(len(pm)):pencil.append({piv,*(offset+i for i,t in enumerate(tag) if t==g)})
        pairs={u:[] for u in combinations(range(len(tag)),2) if tag[u[0]]!=tag[u[1]]}
        owned=[[] for _ in range(m)]; sels=defaultdict(list); orbit={}
        for k,count in Counter(om).items():
            for L in combinations(range(len(tag)),k):
                if len({tag[i] for i in L})!=k:continue
                t=pool.id();sels[k].append(t)
                if k==max(om):orbit.setdefault(tuple(sorted(pm[tag[i]] for i in L)),t)
                for u in combinations(L,2):pairs[u].append(t)
                opts=[]
                for j in range(m):
                    x=pool.id();opts.append(x);owned[j].append(x)
                    selected.append((x,{j+(0 if c else a),*(i+offset for i in L)}))
                    for i in L:mixed[(i,j) if c==0 else (j,i)].append(x)
                    clauses.append([-x,t])
                clauses.append([-t]+opts);card(opts,1,False)
            if k>2:card(sels[k],count,True)
        for V in pairs.values():card(V,1,True)
        clauses.extend(owned);clauses.append(list(orbit.values()))
    for V in mixed.values():card(V,1,False)
    with Solver(name="cadical195",bootstrap_with=clauses) as so:
        so.conf_budget(budget);res=so.solve_limited()
        if res is not True:return res,None
        yes={x for x in so.get_model() if x>0}
    L=pencil+[u for x,u in selected if x in yes]
    for i,j in product(range(a),range(a,piv)):
        if not any({i,j}<=z for z in L):L.append({i,j})
    assert sum(C(len(z),2) for z in L)==len({t for z in L for t in combinations(sorted(z),2)})==C(piv+1,2)
    assert all(1 in (int(piv in z),sum(t<a for t in z),sum(a<=t<piv for t in z)) for z in L)
    return True,(L,max(pencil,key=len),piv)

def sweep(L,inf,piv):
    cols=[];events=defaultdict(list)
    for line in L:
        if line==inf:continue
        z=sorted(line-inf)
        if piv in line:cols.append(z)
        elif len(z)>=2:
            I=line&inf
            events[("marked",min(I)) if I else ("free",tuple(z))].append(z)
    E=list(events.values());g={x:i for i,c in enumerate(cols) for x in c}
    ep={t:e for e,bs in enumerate(E) for z in bs for t in combinations(z,2)}
    assert len(ep)==sum(g[i]!=g[j] for i,j in combinations(g,2))
    pool=IDPool();cnf=[];memo={}
    def lt(tag,x,y):
        assert x!=y
        return pool.id((tag,x,y)) if x<y else -pool.id((tag,y,x))
    def total(tag,items):
        for i,j,k in combinations(sorted(items),3):
            a,b,c=lt(tag,i,j),lt(tag,j,k),lt(tag,i,k)
            cnf.extend(([-a,-b,c],[a,b,-c]))
    total("event",range(len(E)));total("column",range(len(cols)))
    for c in cols:total("y",c)
    def sign(e,i,k):
        if i>k:return -sign(e,k,i)
        if g[i]==g[k]:return lt("y",i,k)
        f=ep[i,k];assert e!=f
        if (e,i,k) not in memo:
            z=memo[e,i,k]=pool.id()
            a,b=lt("column",g[i],g[k]),lt("event",f,e)
            cnf.extend(([a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]))
        return memo[e,i,k]
    for e,bs in enumerate(E):
        for Z in bs:
            for k in g.keys()-set(Z):
                a=sign(e,Z[0],k)
                for i in Z[1:]:
                    b=sign(e,i,k);cnf.extend(([-a,b],[a,-b]))
    with Solver(name="cadical195",bootstrap_with=cnf) as so:
        so.conf_budget(30000);val=so.solve_limited()
        if val is not True:return val
        pos=set(x for x in so.get_model() if x>0)
    def order(tag,V):
        return sorted(V,key=lambda j:sum((abs(l) in pos)==(l>0) for i in V if i!=j for l in [lt(tag,i,j)]))
    gs=order("column",range(len(cols)));ys=[order("y",c) for c in cols]
    perm=[x for g0 in gs for x in ys[g0]]
    for e in order("event",range(len(E))):
        for z in E[e]:
            ix=sorted(perm.index(x) for x in z);assert ix==list(range(ix[0],ix[-1]+1))
            perm[ix[0]:ix[-1]+1]=reversed(perm[ix[0]:ix[-1]+1])
    assert perm==[x for g0 in reversed(gs) for x in ys[g0]]
    return True

for a,b in ((8,11),(9,10)):
    P,Q,S,W=inputs(a,b)
    by=Counter();passed=[]
    for (i,j),w in zip(S,W):
        reasons=[cuts(*P[i],b),cuts(*Q[j],a)]
        label=next((k for k in ("group pairs","exterior point degree","second secant") if k in reasons),"passes all three")
        by[label,bool(w)]+=1
        if label=="passes all three" and w:passed.append((i,j))
    print("sizes",a,b,"three elementary cuts, first reason x BMY pass",dict(sorted(by.items())),flush=True)
    if a==9:
        # Fixed, evenly spaced sample; no inference from the sample to other profiles.
        J=sorted(passed)[::max(1,len(passed)//100)][:100]
        tally=Counter();ids=defaultdict(list); start=monotonic()
        for i,j in J:
            res,model=owner(*P[i],*Q[j],6500)
            if res is True:
                out=sweep(*model)
                if out is True:print("positive sweep",i,j,sorted(tuple(sorted(z)) for z in model[0]),flush=True)
                name="owner SAT, sweep "+str(out)
            else:name="owner "+str(res)
            tally[name]+=1;ids[name].append((i,j))
            if monotonic()-start>235:break
        print("9,10 deterministic owner/sweep sample",sum(tally.values()),dict(tally),
              "owner UNSAT profile IDs",ids["owner False"],flush=True)
```
