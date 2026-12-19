```python
from math import comb
from functools import lru_cache
from collections import Counter
import base64, zlib, time
import numpy as np

start = time.monotonic()

def L(n,k):
    return sum(comb(n,j) for j in range(k+1))

def products(p,q):
    return tuple(2*L(p+2*i,i)*L(q+10-2*i,5-i) for i in range(6))

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def representative(u,w,c,p=5):
    return (1<<(p-u))-1 | w<<p | ((1<<c)-1)<<(p+11)

def prefix_data(masks):
    b=((masks[None,:]>>np.arange(21,dtype=np.int32)[:,None])&1).astype(np.int8)
    return b,np.vstack((np.zeros(len(masks),np.int8),b.cumsum(axis=0,dtype=np.int8)))

# Independent conflict computation on literal 21-bit representatives.
# Keep A fixed. Schedule each bit of B on or before its original position,
# using an unused position outside A whenever one is available. The overlap
# counter is the exact minimum: every forced collision is a prefix shortage.
# Moving A left cannot reduce a shortage. At fixed ranks maximum union is
# rank(A)+rank(B)-minimum intersection.
def min_overlap(b,pr,blanks):
    used=np.zeros(b.shape[1],np.int8)
    for k in range(21):
        used += b[k] & (pr[k]-used==blanks[k])
    return used

V=[(u,w,c) for u in range(6) for c in range(6) for w in range(2048)]
A=np.array([representative(*v) for v in V],np.int32)
b,pr=prefix_data(A)
blanks=np.arange(1,22,dtype=np.int8)[:,None]-pr[1:]
lo=min_overlap(b,pr,blanks)
ok=(lo>=5)&(2*pr[-1]-lo<=16)
V=[v for v,keep in zip(V,ok) if keep]
A=A[ok]
b,pr=prefix_data(A)
blanks=np.arange(1,22,dtype=np.int8)[:,None]-pr[1:]
E=np.empty((len(V),len(V)),bool)
for t in range(len(V)):
    lo=min_overlap(b,pr,blanks[:,t])
    E[t]=(lo<5)|(pr[-1]+pr[-1,t]-lo>16)
assert np.array_equal(E,E.T) and not E.diagonal().any()
deg=E.sum(axis=1)
strength=(pr[5:17]-5).sum(axis=0)
order=sorted(range(len(V)),key=lambda t:(int(deg[t]),-int(strength[t]),V[t]))
F=[pack(E[t,order]) for t in order]
V=[V[t] for t in order]
A=A[order]; pr=pr[:,order].copy()
del b,blanks,E
U,W,C=np.array(V).T
N=len(V); ALL=(1<<N)-1; NA=pack(U+C<5)
assert N==6356 and NA.bit_count()==6344 and max(U+C)==5
J=pr[-1]-5
idx={v:t for t,v in enumerate(V)}
groups=sorted(set((u,c) for u,w,c in V))
G=[pack((U==u)&(C==c)) for u,c in groups]
gid=[groups.index((u,c)) for u,w,c in V]
active=sum(1<<j for j,g in enumerate(G) if g&NA)
allgroups=(1<<len(G))-1
def weights(p,q):
    return tuple(comb(p,u)*comb(q,c) for u,c in groups)

bad=[]; gates=[]; esc=[0]*N
for i in range(6):
    m=5+2*i
    out=(pr[m]<5+i)|(pr[-1]-pr[m+1]>5-i)
    bad.append([]); gates.append([])
    for j in range(12):
        ids=np.flatnonzero(out&(J==j))
        bad[i].append(pack(out&(J==j)))
        r=5+j; k=m+int(j>=6); T=5+i+max(0,j-5)
        t=min(r,k,T-1)
        g=(1<<t)-1 | (((1<<(r-t))-1)<<k)
        gateid=idx.get((5-(g&31).bit_count(),(g>>5)&2047,(g>>16).bit_count()),-1)
        assert bool(len(ids))==(gateid>=0)
        if gateid>=0:
            assert int(A[gateid])==g and gateid in ids
            assert np.all(pr[:,ids]<=pr[:,gateid,None])
        gates[i].append(gateid)
    for v in np.flatnonzero(out):
        esc[v]|=1<<i

def children(x,need):
    best=None
    for i in bits(need):
        z=x; ch=[]
        for j,t in enumerate(gates[i]):
            if t>=0 and z>>t&1:
                ch.append(((i,j),z&~F[t],need&~esc[t]))
            z&=~bad[i][j]
        key=sum(y.bit_count()**2 for _,y,_ in ch),i
        if best is None or key<best[0]:
            best=key,ch
    return best[1]

@lru_cache(maxsize=None)
def mask(gs):
    return sum(G[j] for j in bits(gs))

def layers(w,gs):
    prev=0
    for h in sorted({w[j] for j in bits(gs)}-{0}):
        yield h-prev,sum(1<<j for j in bits(gs) if w[j]>=h)
        prev=h

auditstats=Counter()
def partition(x):
    while x:
        t=(x&-x).bit_length()-1
        K=1<<t; y=x&F[t]
        while y:
            b=y&-y; v=b.bit_length()-1
            K|=b; y&=F[v]
        yield K
        x^=K

def check_clique(K):
    if K&(K-1):
        for v in bits(K):
            assert not (K^(1<<v))&~F[v]

@lru_cache(maxsize=60000)
def audited_count(x):
    total=0; uncovered=x
    for K in partition(x):
        assert K and K&uncovered==K
        check_clique(K)
        uncovered^=K; total+=1
    assert uncovered==0
    auditstats["partition cache misses"]+=1
    auditstats["explicitly checked partition cliques"]+=total
    return total

@lru_cache(maxsize=512)
def isolates(m):
    return sum(1<<t for t in bits(m) if not F[t]&m)

def count_on(x,m):
    z=x&m; singles=z&isolates(m)
    return singles.bit_count()+audited_count(z^singles)

def coefs(x):
    return tuple(count_on(x,g) for g in G)

def dot(a,b):
    return sum(int(i)*int(j) for i,j in zip(a,b))

# Regenerate a particular rectangle's complete charge list on demand.
# The same IDs and charges can be applied throughout the rectangle.
def charges(x,mode,w,gs):
    if mode=="G":
        levels=((w[j],1<<j) for j in bits(gs) if w[j])
    elif mode=="L":
        levels=layers(w,gs)
    else:
        assert mode=="R"
        rem=[w[j] for j in gid]
        x &= mask(sum(1<<j for j in bits(gs) if w[j]))
        while x:
            K=next(partition(x)); vs=list(bits(K))
            d=min(rem[v] for v in vs)
            assert d>0
            yield K,d
            for v in vs:
                rem[v]-=d
                if rem[v]==0:
                    x^=1<<v
        return
    for d,h in levels:
        for K in partition(x&mask(h)):
            yield K,d

ledgers={
    (2,2):"c-jm02?jzaaCdjd#fA%^DG2s)^6_yB@(F^81O=h%0BH$A@X+K@l%cBh!KTCq-6bG4l9}!(M!O>@0KAJt)&",
    (2,3):"c-jm02?jzaaCdjd#fA&fLa{r70sst<Do+",
    (3,3):"c-jm033d<mfdY4T6gHG{$50Ur=eQ#=iIj&M>Vr?EI~J3IQPo0Jx+7^o6$AjH=|A)"}
def seed(p,q):
    seq=iter(zlib.decompress(base64.b85decode(ledgers[p,q])).decode())
    w=weights(p,q); M=max(products(p,q))
    root=mask(sum(1<<j for j,a in enumerate(w) if a))
    stats=Counter(); largest=0
    def visit(x,need):
        nonlocal largest
        op=next(seq); stats[op]+=1
        if op=="S":
            assert need
            for _,y,h in children(x,need):
                visit(y,h)
        elif op=="B":
            t=1727
            assert x>>t&1 and x&F[t]
            # Test dominance on literal first/last-block leftmost reps.
            cone=pack((J==J[t]) & (pr<=pr[:,t,None]).all(axis=0))
            visit(x&~F[t],need)
            visit(x&~cone,need)
        else:
            assert op in ("G","L","R")
            rem={v:w[gid[v]] for v in bits(x)}
            cost=0
            for K,d in charges(x,op,w,allgroups):
                assert K and d>0 and K&x==K
                check_clique(K)
                for v in bits(K):
                    rem[v]-=d
                cost+=d; stats["charges"]+=1
            assert not any(rem.values()) and cost<=M
            largest=max(largest,cost)
    visit(root,63)
    assert next(seq,None) is None
    print("independent seed replay",p,q,products(p,q),dict(stats),"max leaf cost",largest,flush=True)
for p,q in ledgers:
    seed(p,q)

# Validate the unbounded tail of the nonanchor calculation by exact forward
# differences. L(p+2i,i)>=binom(p+3,i), including i=0,1, so Vandermonde
# gives 3*M>=binom(p+q+6,5). All subsequent differences propagate positively.
raw=[2*L(11,5-r) for r in range(5)]
assert all(g.bit_count()==(raw[u+c] if u+c<5 else 2) for g,(u,c) in zip(G,groups))
def gap(n):
    return comb(n+6,5)-3*sum(v*comb(n,r) for r,v in enumerate(raw))
a=[gap(n) for n in range(357,363)]
diff=[]
while a:
    diff.append(a[0]); a=[y-x for x,y in zip(a,a[1:])]
assert min(diff)>0
print("nonanchor raw group counts",raw,"large-N differences",diff,flush=True)

pairs=[(p,q) for p in range(2,179) for q in range(p,357-p)]
GW=np.array([weights(p,q) for p,q in pairs],np.int64)
M=np.array([max(products(p,q)) for p,q in pairs],np.int64)
# All matrix products below are nonnegative sums bounded by N*max weight.
assert N*int(GW.max())<2**63-1
rootcoef=coefs(NA)
surv=np.flatnonzero(GW@np.array(rootcoef,np.int64)>M)
spec={int(k):tuple(layers(tuple(map(int,GW[k])),active)) for k in surv}
for k,ll in spec.items():
    for g in bits(active):
        assert sum(d for d,m in ll if m>>g&1)==GW[k,g]
keys=sorted({m for ll in spec.values() for _,m in ll})
ki={m:i for i,m in enumerate(keys)}
LM=np.zeros((len(surv),len(keys)),np.int64)
row=np.full(len(pairs),-1,np.int32)
for t,k in enumerate(surv):
    row[k]=t
    for d,m in spec[int(k)]:
        LM[t,ki[m]]=d

def replay_shared(emit=None):
    stats=Counter(); leftovers=[]
    def record(x,path,mode,ks,costs,counts):
        a=0
        while a<len(ks):
            b=a; k=int(ks[a]); p,l=pairs[k]
            while (b+1<len(ks) and int(ks[b+1])==int(ks[b])+1
                   and pairs[int(ks[b+1])][0]==p and costs[b+1]<=M[k]):
                b+=1
            top=int(ks[b]); h=pairs[top][1]
            assert h-l==b-a and int(costs[b])<=int(M[k])
            stats[mode+" rectangles"]+=1
            stats[mode+" branch-parameter pairs"]+=h-l+1
            stats[mode+" replayable clique charges"]+=int(counts[b])
            if emit is not None:
                emit(path,(p,l,h),mode,int(costs[b]),charges(x,mode,weights(p,h),active))
            a=b+1
    stack=[(NA,63,(),np.arange(len(pairs)))]
    while stack:
        x,need,path,ks=stack.pop(); stats["nodes"]+=1
        c=np.array(coefs(x),np.int64)
        cost=GW[ks]@c; num=(GW[ks]>0)@c; ok=cost<=M[ks]
        record(x,path,"G",ks[ok],cost[ok],num[ok])
        ks=ks[~ok]
        if not len(ks):
            continue
        if need:
            stack.extend((y,h,path+(step,),ks) for step,y,h in reversed(children(x,need)))
            continue
        assert np.all(row[ks]>=0)
        A=LM[row[ks]]
        cols=np.flatnonzero(A.any(axis=0))
        c=np.array([count_on(x,mask(keys[int(j)])) for j in cols],np.int64)
        A=A[:,cols]
        cost=A@c; num=(A>0)@c; ok=cost<=M[ks]
        record(x,path,"L",ks[ok],cost[ok],num[ok])
        leftovers.extend((pairs[int(k)],path,int(v)) for k,v in zip(ks[~ok],cost[~ok]))
    assert len(leftovers)==9 and all(k==(2,2) for k,_,_ in leftovers)
    print("finite parameter pairs",len(pairs),"closed at root",len(pairs)-len(surv),
          "shared replay",dict(stats),"exceptions covered by full (2,2) seed",len(leftovers),
          "partition audit",dict(auditstats),"seconds",round(time.monotonic()-start,2),flush=True)

replay_shared()
```
