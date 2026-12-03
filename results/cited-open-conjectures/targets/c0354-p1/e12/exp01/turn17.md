```python
from math import comb, prod
from functools import cache
from fractions import Fraction as F
from collections import Counter, deque
from pathlib import Path
import tempfile, time, gzip, json, hashlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-price-expansion17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,t):
    r,e = divmod(n-t,2)
    return (1 << e)*sum(C(n-e,i) for i in range(r+1))

@cache
def AK(n,k,t):
    if t<=max(0,2*k-n):
        return C(n,k)
    if t>k:
        return 0
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

# Counts and Johnson eigenvalues for EXACT overlaps. For the s-th
# harmonic component evaluate the operator on prod(x_b-x_c) for s
# disjoint distinguished pairs, at a word taking the first point of
# each pair. The trivial component is the ordinary hypergeometric row.
@cache
def D(n,k,l):
    return tuple(C(k,i)*C(n-k,l-i) for i in range(min(k,l)+1))

@cache
def E(n,k,l):
    return tuple(tuple(sum((-1)**(s-j)*C(s,j)*C(k-j,i-j)*C(n-k-s+j,l-i-s+j)
                           for j in range(s+1)) for i in range(min(k,l)+1))
                 for s in range(min(k,l,n-k,n-l)+1))

def convcut(a,b,c):
    if c<0:
        return 0
    return sum(x*sum(b[:c-i+1]) for i,x in enumerate(a[:c+1]) if x)

@cache
def degree(m,v,x,y,c):
    k,h=x;l,j=y
    return convcut(D(m,k,l),D(v,h,j),c)

@cache
def spec(m,v,x,y,c):
    k,h=x;l,j=y
    A,G=E(m,k,l),E(v,h,j)
    return tuple(convcut(a,b,c) for a in A for b in G)

@cache
def mixing(m,v,x,y,c):
    a=spec(m,v,x,y,c); b=spec(m,v,y,x,c)
    assert a[0]==degree(m,v,x,y,c)>0 and b[0]>0
    z=max((u*w for u,w in zip(a[1:],b[1:])),default=0)
    assert 0<=z<=a[0]*b[0]
    return F(z,a[0]*b[0])

# Verify the spectrum for each block pair and every nonempty triangular
# conflict relation, not just for rectangular subrelations.
smallchecks=0
for m,v in [(3,3),(4,2)]:
    cells={}
    for s in range(1<<(m+v)):
        x=((s&((1<<m)-1)).bit_count(),(s>>m).bit_count())
        cells.setdefault(x,[]).append(s)
    for x,X in cells.items():
        for y,Y in cells.items():
            overlap=np.array([[(i&j).bit_count() for j in Y] for i in X])
            for c in range(int(overlap.min()),int(overlap.max())+1):
                M=(overlap<=c).astype(float)
                ss=np.linalg.svd(M,compute_uv=False)
                obs=(ss[1]/ss[0])**2 if len(ss)>1 else 0
                assert abs(float(mixing(m,v,x,y,c))-obs)<1e-9
                assert degree(m,v,x,y,c)==int(M[0].sum())
                smallchecks+=1
print("literal spectrum checks:",smallchecks,flush=True)

# Exact arbitrary-precision max-flow; in particular this does not cast
# the (44,12,15), (53,16,20), or (62,20,25) capacities to int32.
def transport(wo,wp,adj):
    n,m=len(wo),len(wp); s,t=n+m,n+m+1
    G=[[] for _ in range(t+1)]
    def edge(u,v,z):
        a=[v,z,None]; b=[u,0,a]; a[2]=b
        G[u].append(a); G[v].append(b)
        return b
    for i,w in enumerate(wo):
        edge(s,i,w)
    for j,w in enumerate(wp):
        edge(n+j,t,w)
    inf=min(sum(wo),sum(wp))+1
    refs=[(i,j,edge(i,n+j,inf)) for i,js in enumerate(adj) for j in js]
    val=0
    while True:
        lev=[-1]*len(G); lev[s]=0; Q=deque([s])
        while Q:
            u=Q.popleft()
            for v,w,_ in G[u]:
                if w and lev[v]<0:
                    lev[v]=lev[u]+1;Q.append(v)
        if lev[t]<0:
            break
        it=[0]*len(G)
        def dfs(u,z):
            if u==t:
                return z
            while it[u]<len(G[u]):
                e=G[u][it[u]]; v,w,back=e
                if w and lev[v]==lev[u]+1:
                    f=dfs(v,min(w,z))
                    if f:
                        e[1]-=f; back[1]+=f
                        return f
                it[u]+=1
            return 0
        while (f:=dfs(s,inf)):
            val+=f
    cert=[(i,j,b[1]) for i,j,b in refs if b[1]]
    su=[0]*n; sv=[0]*m
    for i,j,w in cert:
        assert j in adj[i]
        su[i]+=w;sv[j]+=w
    assert sum(su)==sum(sv)==val
    assert all(x<=w for x,w in zip(su,wo)) and all(x<=w for x,w in zip(sv,wp))
    ins=[i for i in range(n) if lev[i]>=0]
    dels=set(j for i in ins for j in adj[i])
    assert sum(wo[i] for i in ins)-sum(wp[j] for j in dels)==sum(wo)-val
    return sum(wo)-val,cert

def run(p,q,r,secs):
    stop=min(start+275,time.monotonic()+secs)
    n=p+q+17; m=p+2*r; t=8-r; v=q+2*t
    bench=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(bench)
    def weight(x):
        return C(m,x[0])*C(v,x[2])
    def limit(x,y):
        return max(p,sum(x)+sum(y)-n+q)-1-x[1]*y[1]
    def deg(x,y):
        return degree(m,v,x[::2],y[::2],limit(x,y))
    def lam(x,y):
        return mixing(m,v,x[::2],y[::2],limit(x,y))
    cells=[(k,z,h) for k in range(m+1) for z in range(2) for h in range(v+1)
           if p<=k+z+h<=n-q]
    P=[x for x in cells if x[0]>=p+r and x[2]<=t]
    ps=set(P)
    wp=list(map(weight,P)); assert sum(wp)==B
    outsiders=[x for x in cells if x not in ps]
    prices={x:sum(deg(x,y) for y in P) for x in outsiders}
    levels=sorted(set(prices.values()))
    assert levels[0]>0
    def basic(c):
        O=[x for x in outsiders if prices[x]<=c]
        adj=[[j for j,y in enumerate(P) if deg(x,y)] for x in O]
        gain,flow=transport(list(map(weight,O)),wp,adj)
        return gain,[O,flow]
    i=0
    while i<len(levels) and not basic(levels[i])[0]:
        i+=1
    if i==len(levels):
        print("all trades closed",n,p,q,B,flush=True)
        return
    initial=i
    firstgain,bad=basic(levels[i])
    _,basecert=basic(levels[i-1] if i else 0)
    print("case",(n,p,q),"splits",bench,"min single price",levels[0],
          "first positive raw closure: price, gain",levels[i],firstgain,flush=True)

    def test(c,budget):
        O=[x for x in outsiders if prices[x]<=c]
        J=[j for j,y in enumerate(P) if any(deg(x,y) for x in O)]
        X=O+[P[j] for j in J]
        I=len(O); N=len(X); W=list(map(weight,X))
        gainweights=W[:I]+[-w for w in W[I:]]
        cap=W[:]
        for j,x in enumerate(O):
            k,z,h=x; lim=limit(x,x)
            cap[j]=min(cap[j],AK(m+v,k+h,lim+1))
            if deg(x,x):
                eig=spec(m,v,x[::2],x[::2],lim)
                least=min(eig)
                assert least<0
                cap[j]=min(cap[j],W[j]*(-least)//(eig[0]-least))
        rel=[]
        for i0,x in enumerate(O):
            for j in range(i0+1,N):
                y=X[j]
                if (d:=deg(x,y)):
                    assert d*W[i0]==deg(y,x)*W[j]
                    rel.append((i0,j,lam(x,y),d,deg(y,x)))
        # Variables: outside occupancy and INSIDE DELETION fractions.
        # If x occupies fraction f, any partner orbit must omit at least
        # e(f)=f/(lambda+(1-lambda)f), by expander mixing. This is
        # concave, hence its chord is a valid linear LOWER bound.
        def expansion(lam,f):
            return f/(lam+(1-lam)*f) if f else F(0)
        def calc(lo,hi):
            for _ in range(4):
                change=False
                for ii,j,la,degij,degji in rel:
                    for s,t0,dc in ((ii,j,degij),(j,ii,degji)):
                        if s>=I:
                            continue
                        x=F(lo[s],W[s])
                        if not x:
                            continue
                        required=max(dc,(z:=expansion(la,x)*W[t0]).__ceil__())
                        if t0<I:
                            v0=W[t0]-required
                            if hi[t0]>v0:
                                hi[t0]=v0;change=True
                        elif lo[t0]<required:
                            lo[t0]=required;change=True
                if any(l>h for l,h in zip(lo,hi)):
                    return None
                if not change:
                    break
            rows=[]
            for ii,j,la,_,__ in rel:
                for s,t0 in ((ii,j),(j,ii)):
                    if s>=I or not hi[s]:
                        continue
                    l=F(lo[s],W[s]); u=F(hi[s],W[s])
                    e=expansion(la,l)
                    slope=(expansion(la,u)-e)/(u-l) if u>l else F(0)
                    rhs=slope*l-e+(t0<I)
                    rows.append((s,slope,t0,1 if t0<I else -1,rhs))
            if not rows:
                return sum(w*(hi[j] if j<I else lo[j])//W[j]
                           for j,w in enumerate(gainweights)),[],None
            rr=[];cc=[];dd=[];bb=[]
            for k,(s,g,j,h,b0) in enumerate(rows):
                rr.extend((k,k));cc.extend((s,j));dd.extend((float(g),h));bb.append(float(b0))
            A=coo_matrix((dd,(rr,cc)),shape=(len(rows),N)).tocsr()
            divisor=max(W)
            res=linprog(-np.array(gainweights,dtype=float)/divisor,A_ub=A,b_ub=bb,
                        bounds=[(l/w,h/w) for l,h,w in zip(lo,hi,W)],method="highs")
            if not res.success:
                # A floating infeasibility is NOT a certificate.
                return sum(hi[:I])-sum(lo[I:]),[],None
            rem=list(map(F,gainweights)); roof=F(0); valid=[]
            for k in np.flatnonzero(res.ineqlin.marginals<0):
                y=F.from_float(-float(res.ineqlin.marginals[k]))*divisor
                s,g,j,h,b0=rows[k]
                rem[s]-=y*g;rem[j]-=y*h;roof+=y*b0
                valid.append([int(k),y.numerator,y.denominator])
            roof+=sum(w*F(h if w>=0 else l,wt) for w,l,h,wt in zip(rem,lo,hi,W))
            return roof.__floor__(),valid,res.x

        # A family whose largest individual price is c must contain at
        # least one actual member of an orbit of price exactly c.
        anchors=[j for j,x in enumerate(O) if prices[x]==c]
        if p==q and r==t:
            anchors=[j for j in anchors if O[j]<=(v-O[j][2],1-O[j][1],m-O[j][0])]
        unopened=[]; record=[]; allclosed=True; visited=0; rootbound=None
        for anchor in anchors:
            lo=[0]*N;lo[anchor]=1
            pending=[("",lo,cap[:])]
            while pending and visited<budget and time.monotonic()<stop:
                path,lo,hi=pending.pop(); visited+=1
                ans=calc(lo,hi)
                if ans is None:
                    record.append([anchor,path,"empty"])
                    continue
                roof,cert,sol=ans
                if rootbound is None:
                    rootbound=roof
                if roof<=0:
                    record.append([anchor,path,"dual",roof,cert])
                    continue
                if sol is None:
                    record.append([anchor,path,"open",roof])
                    allclosed=False
                    break
                score=None
                for s,j,la,_,__ in rel:
                    d0=(1-sol[j] if j<I else sol[j])
                    x=max(0.,min(1.,sol[s]))
                    e=float(expansion(la,F.from_float(x)))
                    if e<=d0+1e-9:
                        continue
                    for h in (s,j) if j<I else (s,):
                        if hi[h]<=lo[h]:
                            continue
                        mid=max(lo[h],min(hi[h]-1,int(sol[h]*W[h])))
                        if mid==hi[h]-1 and hi[h]-lo[h]>8:
                            mid=(lo[h]+hi[h])//2
                        v0=(e-d0)*min(W[s],W[j])
                        if score is None or v0>score[0]:
                            score=(v0,h,mid)
                if score is None:
                    # An integral union of orbit cells is a witness only
                    # after a direct check of every self-pair and pair.
                    chosen=[X[h] for h in range(N) if
                            (h<I and sol[h]>.99999999) or (h>=I and sol[h]<1e-8)]
                    chosen.extend(P[j] for j in range(len(P)) if j not in J)
                    w=sum(map(weight,chosen))
                    if w>B and all(not deg(x,y) for h,x in enumerate(chosen) for y in chosen[h:]):
                        for h,x in enumerate(chosen):
                            for y in chosen[h:]:
                                one=sum(max(0,i+j-d) for i,j,d in zip(x,y,(m,1,v)))
                                zero=sum(max(0,d-i-j) for i,j,d in zip(x,y,(m,1,v)))
                                assert one>=p and zero>=q
                        assert w>max(K(z,p)*K(n-z,q) for z in range(p,n-q+1))
                        print("VERIFIED WIN",n,p,q,(m,1,v),chosen,w,bench,flush=True)
                        raise SystemExit
                    record.append([anchor,path,"open",roof])
                    allclosed=False
                    break
                _,h,mid=score
                record.append([anchor,path,"split",h,mid])
                l2=lo[:];l2[h]=mid+1
                h1=hi[:];h1[h]=mid
                pending.extend([(path+"1",l2,hi[:]),(path+"0",lo[:],h1)])
            if pending:
                unopened.extend((anchor,path) for path,l,h in pending)
                allclosed=False
            if not allclosed:
                break
        return allclosed,dict(c=c,outsiders=O,inside_indices=J,tree=record,
                              pending=unopened,first_anchor_bound=rootbound),visited

    logs=[]; nodes=0
    for j in range(initial,min(len(levels),initial+65)):
        if time.monotonic()>stop:
            break
        ok,rec,count=test(levels[j],70)
        logs.append(rec);nodes+=count
        if not ok:
            break
        i=j+1
    print("audited spectral closure: further complete price levels",i-initial,
          "branch nodes",nodes,"minimum necessary product deletions",
          levels[i] if i<len(levels) else "no winner",
          "first/last anchored gain upper bounds",
          [logs[k]["first_anchor_bound"] for k in ([0,-1] if logs else [])],
          "elapsed",round(time.monotonic()-start,2),flush=True)
    obj=dict(n=n,p=p,q=q,r=r,blocks=[m,1,v],split=bench,prices=list(prices.values()),
             product=P,outsiders=outsiders,first_raw_price=levels[initial],
             basic_zero=basecert,basic_positive=bad,branch_certificates=logs,
             first_unexcluded_price=levels[i] if i<len(levels) else None)
    raw=json.dumps(obj,separators=(",",":")).encode()
    (out/f"{p}-{q}.json.gz").write_bytes(gzip.compress(raw,mtime=0))
    print("certificate SHA256",hashlib.sha256(raw).hexdigest(),flush=True)

for job in [(4,4,4,84),(8,10,3,44),(4,5,3,34),(12,15,3,34),
            (20,25,3,26),(16,20,3,24),(2,2,4,16),(3,4,3,10)]:
    if time.monotonic()-start>267:
        break
    run(*job)
```
