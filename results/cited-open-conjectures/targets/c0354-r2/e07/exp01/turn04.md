```python
from itertools import product
from math import comb, prod
from time import monotonic
from collections import Counter
import numpy as np

m,t,d=18,2,9
B=(9,9,9,9)
thresholds=(2,1,2,2)
n=2*m+1
H={a:sum(comb(a,k) for k in range((a+t)//2,a+1))
   for a in range(t,n-t+1,2)}
M=max(H[a]*H[b] << (n-a-b) for a in H for b in H if a+b<=n)
target=M//2+1

def indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask^=bit

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def parts(x,y,X,Y):
    h,l=np.maximum(x,y),np.minimum(x,y)
    H,L=np.maximum(X,Y),np.minimum(X,Y)
    opp=(x<y)|(X<Y)
    a,c=np.where(opp,L,H),np.where(opp,H,L)
    pos=lambda v:np.maximum(v,0)
    s,r=h+a-9,l+c-9
    f,g=h-c,l-a
    return pos(s)+pos(r),pos(-s)+pos(-r),pos(f)+pos(g),pos(-f)+pos(-g)

V=np.array(list(product(range(10),repeat=4)),dtype=np.int16)
S=[parts(V[:,j],V[:,j+2],V[:,j],V[:,j+2]) for j in (0,1)]
V=V[np.logical_and.reduce([a+b>=c for a,b,c in zip(S[0],S[1],thresholds)])]
weight=lambda u:prod(comb(9,x) for x in u)
U=sorted(map(tuple,V.tolist()),key=lambda u:-weight(u))
W=list(map(weight,U))
V=np.array(U,dtype=np.int16)
N=len(U)
full=(1<<N)-1
ids={u:i for i,u in enumerate(U)}
req=[]
upper=[0]*N
for i,u in enumerate(U):
    orbit={u}
    for j in (0,1):
        if u[j]<u[j+2]:
            for v in orbit.copy():
                w=list(v)
                w[j],w[j+2]=w[j+2],w[j]
                orbit.add(tuple(w))
    mask=sum(1<<ids[v] for v in orbit)
    req.append(mask)
    for j in indices(mask): upper[j]|=1<<i

tables=[]
for j in (0,1):
    X,Y=V[:,j],V[:,j+2]
    tab={}
    for x,y in set(zip(X.tolist(),Y.tolist())):
        S=parts(x,y,X,Y)
        tab[x,y]=tuple(bits(s>=i) for s,c in zip(S,thresholds)
                       for i in (range(1,c+1) if j==0 else range(c,0,-1)))
    tables.append(tab)
adj=[]
for i,(x,y,z,h) in enumerate(U):
    row=full
    for a,b in zip(tables[0][x,z],tables[1][y,h]): row &= a|b
    assert row>>i&1
    adj.append(row)
P=sum(1<<i for i,u in enumerate(U) if sum(u[:2])>=10 and sum(u[2:])<=8)
assert 2*sum(W[i] for i in indices(P))==M

def cover(active,mode):
    residual=W.copy()
    live=active
    ub=0
    groups=[]
    while live:
        cand=live
        group=[]
        while cand:
            prefer=0
            if mode==1 and not group: prefer=P
            if mode==2 and len(group)==1: prefer=P
            if mode==3 and not group: prefer=full^P
            cand0=(cand&prefer) or cand
            j=(cand0&-cand0).bit_length()-1
            group.append(j)
            cand &= ~adj[j]
        amt=min(residual[j] for j in group)
        groups.append((amt,group))
        ub+=amt
        for j in group:
            residual[j]-=amt
            if not residual[j]: live^=1<<j
    return ub,groups

def conditional(active,groups):
    # For inclusion of v, discard cover classes wholly outside N[v].
    # For exclusion of v, discard classes all of whose members require v.
    lost_in=np.zeros(N,np.int64)
    lost_out=np.zeros(N,np.int64)
    nb=(N+7)//8
    for amt,cl in groups:
        neighbors=0
        common=req[cl[0]]
        for j in cl:
            neighbors |= adj[j]
            common &= req[j]
        missing=active & ~neighbors
        if missing:
            a=np.unpackbits(np.frombuffer(missing.to_bytes(nb,"little"),np.uint8),
                            bitorder="little",count=N)
            lost_in += amt*a.astype(np.int64)
        for j in indices(common&active): lost_out[j]+=amt
    return lost_in,lost_out

start=monotonic()
stats=Counter()
def search(active,fixed,need,depth=0):
    if monotonic()-start>235: raise TimeoutError
    stats["nodes"]+=1
    if need<=0: return fixed
    if not active: return None
    bestin=bestout=None
    for mode in range(4):
        ub,groups=cover(active,mode)
        if ub<need:
            stats["closed by cover"]+=1
            return None
        lin,lout=conditional(active,groups)
        bin_=ub-lin
        bout=ub-lout
        bestin=bin_ if bestin is None else np.minimum(bestin,bin_)
        bestout=bout if bestout is None else np.minimum(bestout,bout)
        no=active&bits(bestin<need)
        yes=active&bits(bestout<need)
        if depth==0:
            print("root active,fixed,need,mode,cover,must drop,must take",
                  active.bit_count(),fixed.bit_count(),need,mode,ub,
                  no.bit_count(),yes.bit_count(),flush=True)
        if no or yes:
            drop=take=0
            for j in indices(no): drop |= upper[j]
            for j in indices(yes): take |= req[j]
            take &= ~fixed
            if take&(~active|drop): return None
            allowed=active&~drop
            gain=0
            for j in indices(take):
                allowed &= adj[j]
                gain+=W[j]
            if take&~allowed: return None
            stats["conditional rounds"]+=1
            return search(allowed&~take,fixed|take,need-gain,depth)
    # Both branches respect the orientation implications. Prefer a split
    # whose worse conditional bound is smallest.
    j=min(indices(active),key=lambda j:(max(bestin[j],bestout[j]),
                min(bestin[j],bestout[j]),-W[j]))
    stats["splits"]+=1
    take=req[j]&~fixed
    assert not take&~active
    allowed=active&~take
    for k in indices(take): allowed &= adj[k]
    hit=search(allowed,fixed|take,need-sum(W[k] for k in indices(take)),depth+1)
    if hit is not None: return hit
    return search(active&~upper[j],fixed,need,depth+1)

try:
    hit=search(full,0,target)
    print("decision","NO" if hit is None else "HIT","M",M,
          "stats",dict(stats),"seconds",round(monotonic()-start,2),flush=True)
    if hit is not None:
        retained=[U[i] for i in indices(hit)]
        mins=[2*m]*4
        for u,v in product(retained,repeat=2):
            w=v[2:]+v[:2]
            vals=(sum(max(0,x+y-b) for x,y,b in zip(u,v,B)),
                  sum(max(0,b-x-y) for x,y,b in zip(u,v,B)),
                  sum(max(0,x-y) for x,y in zip(u,w)),
                  sum(max(0,y-x) for x,y in zip(u,w)))
            mins=list(map(min,mins,vals))
        mass=2*sum(weight(u) for u in retained)
        assert mass>M and all(x>=y for x,y in zip(mins,thresholds))
        print("CERTIFICATE",m,t,d,B,retained,mins,mass,M,flush=True)
except TimeoutError:
    print("OPEN",dict(stats),"seconds",round(monotonic()-start,2),flush=True)
```
