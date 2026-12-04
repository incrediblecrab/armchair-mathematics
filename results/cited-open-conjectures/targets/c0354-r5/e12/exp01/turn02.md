```python
from math import comb
from functools import lru_cache
from collections import Counter
import base64, zlib, time
import numpy as np

start = time.monotonic()
def L(a,k):
    return sum(comb(a,j) for j in range(k+1))
def products(p,q):
    return [2*L(p+2*i,i)*L(q+10-2*i,5-i) for i in range(6)]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def typ(x,p):
    return p-(x&((1<<p)-1)).bit_count(), (x>>p)&2047, (x>>(p+11)).bit_count()

P=np.array([[(w&((1<<k)-1)).bit_count() for k in range(12)]
            for w in range(2048)],np.int8)
D=np.zeros((2048,2048),np.int8)
for k in range(12):
    a=P[:,k]
    np.maximum(D,a[:,None]+a[None,:]-k,out=D)
V=[(u,w,c) for u in range(6) for c in range(6-u) for w in range(2048)
   if D[w,w]>=max(2*u,2*c+2*w.bit_count()-11)]
U,W,C=np.array(V).T
E=np.empty((len(V),len(V)),bool)
for t,(u,w,c) in enumerate(V):
    E[t]=D[w,W]<np.maximum(u+U,c+C+w.bit_count()+P[W,-1]-11)
assert not E.diagonal().any() and np.array_equal(E,E.T)
deg=E.sum(axis=1)
order=sorted(range(len(V)),key=lambda t:(int(deg[t]),-int(P[W[t]].sum()-12*U[t]),V[t]))
F=[pack(E[t,order]) for t in order]
del E
V=[V[t] for t in order]
U,W,C=U[order],W[order],C[order]
N=len(V)
idx={v:t for t,v in enumerate(V)}
J=P[W,-1]+C-U
H=P[W]-U[:,None]
NA=pack(U+C<5)
groups=sorted(set((u,c) for u,w,c in V))
G=[pack((U==u)&(C==c)) for u,c in groups]
gid=[groups.index((u,c)) for u,w,c in V]
def gw(p,q):
    return tuple(comb(p,u)*comb(q,c) for u,c in groups)

bad=[]; gates=[]; escapes=[0]*N
for i in range(6):
    outside=H[np.arange(N),2*i+(J>=6).astype(int)] < i+np.maximum(0,J-5)
    bad.append([pack(outside&(J==j)) for j in range(12)])
    gates.append([])
    for j in range(12):
        p=q=5
        r=p+j; m=p+2*i+int(j>=6)
        t=min(r,m,p+i+max(0,j-5)-1)
        g=(1<<t)-1 | (((1<<(r-t))-1)<<m)
        v=idx.get(typ(g,p),-1) if r-t<=p+q+11-m else -1
        gates[-1].append(v)
        assert v<0 or bad[i][j]>>v&1
    for v in np.flatnonzero(outside):
        escapes[v]|=1<<i

def children(x,need):
    best=None
    for i in bits(need):
        z=x; ch=[]
        for j,t in enumerate(gates[i]):
            if t>=0 and z>>t&1:
                ch.append(((i,j),z&~F[t],need&~escapes[t]))
            z&=~bad[i][j]
        key=(sum(y.bit_count()**2 for _,y,_ in ch),i)
        if best is None or key<best[0]:
            best=(key,ch)
    return best[1]

def cliques(x):
    while x:
        y=x; K=0
        while y:
            b=y&-y; K|=b; y&=F[b.bit_length()-1]
        yield K
        x^=K

@lru_cache(maxsize=60000)
def cc(x):
    return sum(1 for _ in cliques(x))

@lru_cache(maxsize=1000)
def locally_isolated(mask):
    return sum(1<<v for v in bits(mask) if not F[v]&mask)
def count_on(x,mask):
    z=x&mask; iso=locally_isolated(mask)
    return (z&iso).bit_count()+cc(z&~iso)
def coef(x):
    return tuple(count_on(x,g) for g in G)

@lru_cache(maxsize=None)
def mask_for(groupbits):
    return sum(G[j] for j in bits(groupbits))
def layers(w,allowed):
    vals=sorted(set(w[j] for j in bits(allowed))-{0})
    prev=0
    for h in vals:
        yield h-prev, sum(1<<j for j in bits(allowed) if w[j]>=h)
        prev=h
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

def charges(mode,x,w):
    if mode=="G":
        for j,g in enumerate(G):
            if w[j]:
                for K in cliques(x&g):
                    yield K,w[j]
    elif mode=="L":
        for d,groupset in layers(w,(1<<len(G))-1):
            for K in cliques(x&mask_for(groupset)):
                yield K,d
    else:
        assert mode=="R"
        rem=[w[j] for j in gid]
        x &= mask_for(sum(1<<j for j,v in enumerate(w) if v))
        while x:
            y=x; K=0; vs=[]
            while y:
                b=y&-y; v=b.bit_length()-1; vs.append(v); K|=b
                y&=F[v]
            d=min(rem[v] for v in vs)
            assert d>0
            yield K,d
            for v in vs:
                rem[v]-=d
                if rem[v]==0:
                    x^=1<<v

# At equal rank, a shifted occurrence of b forces the leftmost representative
# of t if b's leftmost representative has no larger prefix count than t's.
# At the two end blocks the endpoint comparisons suffice for leftmost reps.
byrank=[np.flatnonzero(J==j) for j in range(12)]
@lru_cache(maxsize=None)
def cone(t):
    ids=byrank[J[t]]
    vs=ids[(H[ids]<=H[t]).all(axis=1)]
    return sum(1<<int(v) for v in vs)
def pivot(x):
    best=(0,0,0); pick=None
    for v in bits(x):
        a=(F[v]&x).bit_count()
        if a:
            b=(cone(v)&x).bit_count()
            score=min(a,b),a+b,-v
            if score>best:
                best=score; pick=v
    return pick

def winner(x,p,q):
    wanted={V[t] for t in bits(x)}
    n=p+11+q
    a=np.array([v for v in range(1<<n) if typ(v,p) in wanted],np.int32)
    pc=np.array([i.bit_count() for i in range(1<<n)],np.int16)
    wt=sum(comb(p,u)*comb(q,c) for u,w,c in wanted)
    sizes=[]
    for i in range(6):
        m=p+2*i; z=np.arange(1<<n)
        sizes.append(int(((pc[z&((1<<m)-1)]>=p+i)&(pc[z>>(m+1)]<=5-i)).sum()))
    assert sizes==products(p,q) and len(a)==wt>max(sizes)
    low=n; high=0
    for k in range(0,len(a),32):
        low=min(low,int(pc[a[k:k+32,None]&a].min()))
        high=max(high,int(pc[a[k:k+32,None]|a].max()))
    assert low>=p and high<=n-q
    codes=np.array(sorted((6*u+c)*2048+w for u,w,c in wanted),dtype="<u2")
    print("WIN",n,p,q,wt,"products",sizes,"ordered pairs",wt**2,
          "min intersection/max union",low,high,"self rank range",
          int(pc[a].min()),int(pc[a].max()),"types (6*u+c)*2048+w <u2 zlib b85",
          base64.b85encode(zlib.compress(codes.tobytes(),9)).decode(),flush=True)
    raise SystemExit

def seed(p,q,emit=None):
    w=gw(p,q); M=max(products(p,q))
    root=mask_for(sum(1<<j for j,a in enumerate(w) if a))
    ls=list(layers(w,(1<<len(G))-1))
    stats=Counter(); ledger=[]; splits=[]; upper=0
    def visit(x,need,path):
        nonlocal upper
        ub=dot(coef(x),w); mode="G"
        if ub>M:
            ub=sum(d*count_on(x,mask_for(gs)) for d,gs in ls); mode="L"
        if ub>M and need:
            ledger.append("S"); stats["S"]+=1
            for step,y,h in children(x,need):
                visit(y,h,path+(step,))
            return
        if ub>M:
            ub=sum(d for K,d in charges("R",x,w)); mode="R"
        if ub>M:
            v=pivot(x)
            if v is None:
                winner(x,p,q)
            ledger.append("B"); stats["B"]+=1
            splits.append((path,v,ub))
            visit(x&~F[v],need,path+((6,v),))
            visit(x&~cone(v),need,path+((7,v),))
            return
        ledger.append(mode); stats[mode]+=1
        # Audit every emitted clique, charge and residual on the actual node.
        rem=[0]*N
        for t in bits(x):
            rem[t]=w[gid[t]]
        cost=0
        for K,d in charges(mode,x,w):
            assert d>0
            for t in bits(K):
                assert K&~(F[t]|(1<<t))==0
                rem[t]-=d
            cost+=d; stats["charges"]+=1
            if emit is not None:
                emit(path,tuple(bits(K)),d)
        assert not any(rem) and cost==ub<=M
        upper=max(upper,cost)
    visit(root,63,())
    print("ALL-ANCHORS-INCLUDED seed",p,q,"M",M,"largest certified escape-leaf UB",upper,
          dict(stats),"post-gate pivots (path,ID,old UB)",splits[:20],
          "preorder ASCII zlib b85",
          base64.b85encode(zlib.compress("".join(ledger).encode(),9)).decode(),flush=True)

for p,q in [(2,2),(2,3),(3,3)]:
    seed(p,q)

# Shared zero-anchor pass. For every closed rectangle the full clique ledger
# can be regenerated with shared(emit=callback); the callback's last argument
# is an iterator of (clique as vertex-ID bitset, exact integer charge).
pairs=[(p,q) for p in range(2,179) for q in range(p,357-p)]
GW=np.array([gw(*pq) for pq in pairs],dtype=np.int64)
bench=np.array([max(products(*pq)) for pq in pairs],dtype=np.int64)
allowed=sum(1<<j for j,g in enumerate(G) if g&NA)
allids=np.arange(len(pairs))
rootcost=GW@np.array(coef(NA),dtype=np.int64)
surv=allids[rootcost>bench]
lspec={int(k):list(layers(tuple(map(int,GW[k])),allowed)) for k in surv}
layerkeys=sorted({gs for ll in lspec.values() for _,gs in ll})
layerid={gs:i for i,gs in enumerate(layerkeys)}
lmat=np.zeros((len(surv),len(layerkeys)),np.int64)
lidx=np.full(len(pairs),-1,np.int32)
for r,k in enumerate(surv):
    lidx[k]=r
    for d,gs in lspec[int(k)]:
        lmat[r,layerid[gs]]=d
print("shared root",len(pairs)-len(surv),"closed,",len(surv),"survivors,",
      len(layerkeys),"distinct weight-threshold masks",flush=True)

def shared(emit=None,limit=250):
    stats=Counter(); unclosed=[]; frontier=[]; worst=[]
    stack=[(NA,63,(),allids)]
    def rects(path,x,ks,ubs,mode):
        # q is contiguous within each recorded row interval; charges at the
        # upper corner cover every weight there, and M is increasing in q.
        a=0
        while a<len(ks):
            b=a; k=int(ks[a]); p,l=pairs[k]
            while (b+1<len(ks) and int(ks[b+1])==int(ks[b])+1
                   and pairs[int(ks[b+1])][0]==p and int(ubs[b+1])<=int(bench[k])):
                b+=1
            k2=int(ks[b]); h=pairs[k2][1]
            assert int(ubs[b])<=int(bench[k])
            stats[mode+" rectangles"]+=1
            if emit is not None:
                emit(path,(p,l,h),mode,int(ubs[b]),charges(mode,x,gw(p,h)))
            a=b+1
    while stack:
        if time.monotonic()-start>limit:
            frontier=stack; break
        x,need,path,ks=stack.pop(); stats["nodes"]+=1
        ub=GW[ks]@np.array(coef(x),np.int64)
        ok=ub<=bench[ks]
        rects(path,x,ks[ok],ub[ok],"G")
        ks=ks[~ok]; ub=ub[~ok]
        if not len(ks):
            continue
        if need:
            stack.extend((y,h,path+(step,),ks) for step,y,h in reversed(children(x,need)))
            continue
        stats["escaped group survivors"]+=len(ks)
        A=lmat[lidx[ks]]
        cols=np.flatnonzero(A.any(axis=0))
        lc=np.array([count_on(x,mask_for(layerkeys[int(j)])) for j in cols],np.int64)
        ub1=A[:,cols]@lc
        ok=ub1<=bench[ks]
        rects(path,x,ks[ok],ub1[ok],"L")
        for k,b in zip(ks[~ok],np.minimum(ub,ub1)[~ok]):
            unclosed.append((int(k),path,int(b)))
    left=sorted(set(k for k,_,_ in unclosed))
    pending=sorted(set(int(k) for _,_,_,ks in frontier for k in ks))
    counts=Counter(pairs[k] for k,_,_ in unclosed)
    print("shared gate+layer",dict(stats),"frontier nodes",len(frontier),
          "frontier parameters",len(pending),"fully escaped open branch/parameter pairs",
          len(unclosed),"distinct open parameters",len(left),
          "most frequent",counts.most_common(12),
          "largest (UB-M,pq,path)",
          sorted(((b-int(bench[k]),pairs[k],path) for k,path,b in unclosed),reverse=True)[:6],
          "seconds",round(time.monotonic()-start,2),flush=True)
    return unclosed,frontier

open_leaves,frontier=shared()
```
