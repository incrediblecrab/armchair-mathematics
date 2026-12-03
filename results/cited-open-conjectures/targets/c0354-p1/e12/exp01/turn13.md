```python
from math import comb
from functools import cache, lru_cache
from collections import Counter
from pathlib import Path
import tempfile, time, gzip, json, hashlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-endcuts17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if t == 0:
        return 1 << n
    if n < t:
        return 0
    r,e = divmod(n-t,2)
    return (1 << e)*L(n-e,r)

@cache
def U(n,k,t):
    if t > k:
        return 0
    if t <= max(0,2*k-n):
        return C(n,k)
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

@cache
def B(n,p,q):
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

@cache
def single(d,p,q,r):
    t = d//2-r
    m,v = p+2*r,q+2*t+1
    return L(m,r)*L(v,t)+sum(max(C(m,h)*C(v-1,t),C(m-1,h-1)*C(v,t+1))
                             for h in range(r+1))

# Replay-independent unconditional caps. The new ingredient is endpoint
# restriction: in the first-bit-zero fiber move a common one of the pair
# into the empty first position in just ONE member. This loses a common
# one and a common zero. Thus, after dropping that bit, the fiber is
# (p+1,q), not merely (p,q-1). In the first-bit-one fiber it is (p-1,q).
# There is an independent reversed/complemented choice at the other end.
templates = {}
@cache
def globalcap(n,p,q):
    if min(p,q)<0 or p+q>n:
        return 0
    if p>q:
        return globalcap(n,q,p)
    if p==0:
        return K(n,q)
    if p==1:
        return K(n-1,q)
    d=n-p-q
    if d<=1:
        return 1<<d
    if d%2==0:
        return globalcap(n+1,p,q)//2
    best=B(n,p,q)
    layers,A,owner=templates[d]
    w=[C(p,a)*C(q,b) for a,b in layers]
    assert sum(x*int(y) for x,y in zip(w,A.max(axis=0))) < 2**63
    w=np.array(w,np.int64)
    good=(owner[:,0]<=p)&(owner[:,1]<=q)
    zero=int((A[good]@w).max(initial=0))
    one=max((max(single(d,p,q,r),single(d,q,p,d//2-r))
             for r in range(max(0,d//2-q),min(p,d//2)+1)),default=0)
    z=min(max(best,one,zero),K(n,p)*K(n,q)//(1<<n))
    if z>best:
        z=min(z,globalcap(n-1,p+1,q)+globalcap(n-1,p-1,q))
    if z>best:
        z=min(z,globalcap(n-1,p,q+1)+globalcap(n-1,p,q-1))
    assert z>=best
    return z

def template(d):
    layers=[(a,b) for a in range(d//2) for b in range(d//2-a)]
    H=[globalcap(d,2*a,2*b) if a+b else 1<<d for a,b in layers]
    s=np.arange(1<<d,dtype=np.int32)
    pc=np.fromiter((i.bit_count() for i in range(1<<d)),np.int16)
    F=np.array([pc[s&((1<<j)-1)] for j in range(d+1)])
    peak=(2*F-np.arange(d+1,dtype=np.int16)[:,None]).max(axis=0)
    order=sorted([(a,b,k) for a,b in layers for k in range(2*a,d+1-2*b)],
                 key=lambda x:(-x[0]-x[1],abs(2*x[2]-d),abs(x[0]-x[1]),x))
    pos={x:i for i,x in enumerate(order)}
    A=np.zeros((len(order),len(layers)),np.int64)
    for h,(a,b) in enumerate(layers):
        ss=s[peak>=np.maximum(2*a,2*pc+2*b-d)]
        for j in range(d+1):
            z=np.bincount((pc[ss]*(d+1)+F[j,ss]).astype(int),
                          minlength=(d+1)**2).reshape(d+1,d+1)
            z=z[:,::-1].cumsum(axis=1)[:,::-1]
            for i,(aa,bb,jj) in enumerate(order):
                if jj!=j:
                    continue
                total=0
                for k in range(2*a,d+1-2*b):
                    t=max(a+aa,j+k+b+bb-d)
                    if pos[a,b,k]>=i and t<=min(k,j):
                        total+=min(int(z[k,t]),U(d,k,max(2*a,2*k+2*b-d)))
                A[i,h]=min(total,H[h])
    templates[d]=layers,A,np.array(order,np.int16)

for d in range(3,18,2):
    template(d)

triangle=[]
for q in range(2,89):
    for p in range(2,q+1):
        n=p+q+17
        z=globalcap(n,p,q)
        if z>B(n,p,q):
            triangle.append((p,q,z-B(n,p,q)))
print("unrestricted endpoint/template sieve, q<=88: closed, open, largest open q:",
      3828-len(triangle),len(triangle),max((q for p,q,g in triangle),default=0),
      "priority and near-tied gaps:",
      [(p,q,g) for p,q,g in triangle if (p,q) in
       {(4,4),(12,15),(16,20),(20,25),(8,10),(4,5),(2,2)}],flush=True)

# An extremal branch supplies a monotone prefix corridor on hits and
# a monotone suffix corridor on zeros. Keep both when peeling. There is
# no assumption on a trade's suppliers, number of outsiders or symmetry.
def canon(cuts):
    z={}
    for j,k in cuts:
        if k>j:
            return None
        if k>0:
            z[j]=max(z.get(j,0),k)
    return tuple(sorted((j,k) for j,k in z.items() if not any(
        t!=j and v-max(0,t-j)>=k for t,v in z.items())))

@lru_cache(maxsize=90000)
def step(n,l,r,hit):
    return (canon([(j-1,k-hit) for j,k in l]),
            canon([(j-(j==n),k-(1-hit)*(j==n)) for j,k in r]))

@lru_cache(maxsize=90000)
def onecount(n,l):
    if not l:
        return 1<<n
    j,threshold=l[0]
    return sum(C(j,i)*onecount(n-j,z) for i in range(threshold,j+1)
               if (z:=canon([(t-j,v-i) for t,v in l[1:]])) is not None)

@lru_cache(maxsize=90000)
def domain(n,l,r):
    if not l:
        return onecount(n,r)
    if not r:
        return onecount(n,l)
    if l[-1][0]+r[-1][0]<=n:
        a,b=l[-1][0],r[-1][0]
        return onecount(a,l)*onecount(b,r)*(1<<(n-a-b))
    ans=0
    for bit in (0,1):
        L1,R1=step(n,l,r,bit)
        if L1 is not None and R1 is not None:
            ans+=domain(n-1,L1,R1)
    return ans

@lru_cache(maxsize=180000)
def sidecap(n,p,l):
    if not l or p>n:
        return K(n,p)
    total=onecount(n,l)
    if not p or any(2*v-j>=p for j,v in l):
        return total
    z=min(total,K(n,p))
    v=0
    for bit in (0,1):
        l1,_=step(n,l,(),bit)
        if l1 is not None:
            v+=sidecap(n-1,p+1-2*bit,l1)
    return min(z,v)

@lru_cache(maxsize=220000)
def boxcap(n,p,q,l,r,depth):
    if p+q>n:
        return 0
    if not l and not r:
        return globalcap(n,p,q)
    z=min(globalcap(n,p,q),domain(n,l,r),
          sidecap(n,p,l)*sidecap(n,q,r)//(1<<n))
    if not z or not depth or not n:
        return z
    # Taking each orientation once is a choice of two valid upper bounds,
    # never two independent contributions to one bound.
    for pp,qq,ll,rr in ((p,q,l,r),(q,p,r,l)):
        if not ll:
            continue
        v=0
        for bit in (0,1):
            l1,r1=step(n,ll,rr,bit)
            if l1 is None or r1 is None:
                continue
            if pp:
                p1,q1=pp+1-2*bit,qq
            else:
                p1,q1=0,max(0,qq-(1-bit))
            v+=boxcap(n-1,p1,q1,l1,r1,depth-1)
        z=min(z,v)
    return z

def branches(p,q):
    for R in range(min(p,7)+1):
        for T in range(min(q,7)+1):
            for x in range(2*R,18-T):
                for y in range(R,18-2*T):
                    # Necessary cross-passage of (R,[x],0) and (0,[y],T).
                    if min(x,y)<R or 17-max(x,y)<T:
                        continue
                    l=canon(((p,p-R),(p+x,p+R)))
                    s=canon(((q,q-T),(q+17-y,q+T)))
                    yield (R,T,x,y),l,s

# At outstanding nodes, perform the requested shared-cost closure on a
# full corridor of literal sets. All outside cells (including partial
# orbits in actual families) may participate. A feasible orbit flow is
# valid by averaging individual conflicting pairs over block permutations.
def cut(n,p,q,tag,l,s,cap_cells=2700):
    radius=max(range(9),key=lambda r:K(p+2*r,p)*K(n-p-2*r,q))
    j=p+2*radius
    cuts=sorted({0,n,j,j+1}|{x for x,v in l}|{n-x for x,v in s})
    widths=np.diff(cuts).tolist()
    Lreq=dict(l); Rreq={n-x:v for x,v in s}
    X=[]
    weights=[]
    prod=[]
    def visit(h,x,ones,zeros,w):
        at=cuts[h]
        if ones<Lreq.get(at,0):
            return
        if h==len(widths):
            if not p<=ones<=n-q:
                return
            pref=[0]
            for z in x:
                pref.append(pref[-1]+z)
            if any(n-u-(ones-pref[cuts.index(u)])<v for u,v in Rreq.items()):
                return
            X.append(x);weights.append(w)
            i=cuts.index(j)
            prod.append(pref[i]>=p+radius and ones-pref[i+1]<=8-radius)
            return
        m=widths[h]
        for z in range(m+1):
            total=ones+z
            if total>n-q or total+n-cuts[h+1]<p:
                continue
            if any(zeros-zz>n-u-v for u,v,zz in ()):
                raise AssertionError
            # At any already entered suffix, its final number of hits
            # must be <= its length minus the required number of zeros.
            if any(sum(x[cuts.index(u):])+z>n-u-v for u,v in Rreq.items() if u<=at):
                continue
            visit(h+1,x+(z,),total,zeros+m-z,w*C(m,z))
            if len(X)>cap_cells:
                return
    visit(0,(),0,0,1)
    if not X or len(X)>cap_cells:
        return None
    W=np.array(weights,np.int64)
    P=np.array(prod,bool)
    I,J=np.flatnonzero(~P),np.flatnonzero(P)
    D=np.array(X,np.int16)
    width=np.array(widths,np.int16)
    rank=D.sum(axis=1)
    rr=[];cc=[]
    for i in I:
        cnt=np.maximum(0,D[i]+D[J]-width).sum(axis=1)
        jj=J[cnt<np.maximum(p,rank[i]+rank[J]-n+q)]
        rr.extend([int(i)]*len(jj));cc.extend(jj.tolist())
    base,total=sum(weights[i] for i in J),sum(weights[i] for i in I)
    sc=max(1,(max(base,total)+(1<<28)-1)//(1<<28))
    wi,wj=W[I]//sc,W[J]//sc
    inf=min(int(wi.sum()),int(wj.sum()))+1
    so,si=len(D),len(D)+1
    G=csr_matrix((np.r_[wi,wj,np.full(len(rr),inf,np.int64)],
                  (np.r_[np.full(len(I),so),J,np.array(rr,int)],
                   np.r_[I,np.full(len(J),si),np.array(cc,int)])),shape=(si+1,si+1))
    ff=maximum_flow(G,so,si)
    fc=ff.flow.tocoo()
    e=(fc.row<so)&(fc.col<so)&(fc.data>0)
    u,v,z=fc.row[e],fc.col[e],fc.data[e].astype(np.int64)*sc
    tally=np.zeros(len(D),np.int64)
    np.add.at(tally,u,z);np.add.at(tally,v,z)
    assert (tally<=W).all() and (~P[u]).all() and P[v].all()
    assert (np.maximum(0,D[u]+D[v]-width).sum(axis=1)<
            np.maximum(p,rank[u]+rank[v]-n+q)).all()
    assert int(z.sum())==int(ff.flow_value)*sc
    return dict(tag=tag,cuts=cuts,cells=X,base=base,outside=total,
                upper=base+total-int(z.sum()),
                transfers=list(zip(u.tolist(),v.tolist(),z.tolist())))

def run(p,q,depth,seconds):
    deadline=min(start+277,time.monotonic()+seconds)
    n=p+q+17
    split=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    b=max(split)
    rows=[]
    for tag,l,r in branches(p,q):
        z=boxcap(n,p,q,l,r,0)
        rows.append((z,tag,l,r))
    stats=Counter()
    residual=[]
    records=[]
    for initial,tag,l,r in sorted(rows,key=lambda h:(-h[0],h[1])):
        z=initial
        used=0
        for dep in (2,4,depth):
            if z<=b or time.monotonic()>=deadline:
                break
            z=min(z,boxcap(n,p,q,l,r,dep))
            used=dep
        records.append([tag,used,z])
        if z>b:
            residual.append((z,tag,l,r))
        else:
            stats[used]+=1
    print("case",(n,p,q),"benchmark",b,"unconditional upper",globalcap(n,p,q),
          "zero-top endpoint boxes",len(rows),"closed by depth",dict(stats),
          "open",len(residual),"largest upper excess",max((z-b for z,*_ in residual),default=0),
          flush=True)
    flows=[]
    for z,tag,l,r in sorted(residual)[:18]:
        if time.monotonic()>min(start+275,deadline+4):
            break
        cert=cut(n,p,q,tag,l,r)
        if cert is not None:
            flows.append(cert)
    print("whole-corridor all-outsider flows:",len(flows),"additional closed",
          sum(f["upper"]<=b for f in flows),
          "minimum audited flow bound minus benchmark",
          min((f["upper"]-b for f in flows),default=None),flush=True)
    raw=json.dumps(dict(p=p,q=q,n=n,split=split,boxes=records,flows=flows),
                   separators=(",",":")).encode()
    (out/f"{p}-{q}.json.gz").write_bytes(gzip.compress(raw,mtime=0))
    print("certificate digest",hashlib.sha256(raw).hexdigest(),
          "elapsed",round(time.monotonic()-start,2),flush=True)
    boxcap.cache_clear();domain.cache_clear();sidecap.cache_clear();step.cache_clear()

for p,q,dep,secs in [(4,4,9,92),(12,15,8,48),(8,10,8,42),
                     (4,5,9,37),(2,2,10,33)]:
    if time.monotonic()-start>263:
        break
    run(p,q,dep,secs)
```
