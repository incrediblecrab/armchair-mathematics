```python
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
import gzip, json, tempfile, time
import numpy as np

# Branch on the occupied (layer, trace-rank) pairs of the highest
# remaining diagonal. Each occupied pair forces its leftmost trace.
# These forced traces constrain EVERY partial-block slice simultaneously.
out = Path(tempfile.mkdtemp(prefix="occupied-rank-slices17-"))
start = time.monotonic()

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))

@cache
def K(n,t):
    if not t: return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def B(s,p,q):
    if not min(p,q): return K(2*s+1+p+q,max(p,q))
    return 2*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

def analytic(s,p,q):
    n=2*s+1+p+q
    if not min(p,q): return K(n,max(p,q))
    if min(p,q)==1: return K(n-1,max(p,q))
    return min(K(n,p+q),(K(n,p)*K(n,q)) >> n)

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def members(b):
    while b:
        h=b&-b
        yield h.bit_length()-1
        b-=h

def clique_masks(pre,ids,a,b,d):
    v=pre[:,ids]
    j=np.arange(d+1,dtype=np.int16)[:,None]
    twins={}
    for i in range(len(ids)):
        z=bits(np.max(v+v[:,i,None]-j,axis=0)>=
               np.maximum(2*a,v[-1]+v[-1,i]+2*b-d))
        assert z>>i&1
        twins.setdefault(z,[]).append(i)
    groups=list(twins.values())
    masks=[sum(1<<j for j in g) for g in groups]
    adj=[sum(1<<j for j,g in enumerate(groups) if z>>g[0]&1)^(1<<i)
         for i,z in enumerate(twins)]
    ans=[]
    def visit(R,P,X):
        if not P:
            if not X: ans.append(sum(masks[i] for i in members(R)))
            return
        pivot=max(members(P|X),key=lambda j:(P&adj[j]).bit_count())
        for i in members(P&~adj[pivot]):
            visit(R|1<<i,P&adj[i],X&adj[i])
            P^=1<<i
            X|=1<<i
    visit(0,(1<<len(adj))-1,0)
    return ans

def signatures(s):
    yield ()
    # In diagonal (a,s-1-a), k=2a+e, e=0,...,3. Against a leftmost
    # trace the prefix test reduces to two binomial block thresholds.
    # If the outermost occupied radii are l,r, every occupied e must
    # satisfy r-a <= e <= 3-(a-l); these bounds are also sufficient
    # for the leftmost traces to pass one another.
    for l in range(s):
        for r in range(l,min(s,l+4)):
            h=4-(r-l)
            for ms in product(*(range(1 if a in (l,r) else 0,1<<h)
                                for a in range(l,r+1))):
                yield tuple((a,r-a+j) for a,m in zip(range(l,r+1),ms)
                            for j in members(m))

M={}
tables={}
with gzip.open(out/"branch-boxes.jsonl.gz","wt") as stream:
    for s in range(9):
        d,m=2*s+1,91-s
        base=np.array([[B(s,p,q) for q in range(m+1)] for p in range(m+1)],
                      dtype=np.int64)
        R=np.array([[analytic(s,p,q) for q in range(m+1)] for p in range(m+1)],
                   dtype=np.int64)
        for r in range(s+1):
            t=s-r
            X=range(2*r,m+2*r+1)
            Y=range(2*t+1,m+2*t+2)
            v=np.outer([L(x,r) for x in X],[L(y,t) for y in Y])
            for i in range(r+1):
                v+=np.maximum(np.outer([C(x-1,i-1) for x in X],[C(y,t+1) for y in Y]),
                              np.outer([C(x,i) for x in X],[C(y-1,t) for y in Y]))
            p,q=max(2,r),max(2,t)
            assert np.all(v[p:,q:]<=base[p:,q:])
        if not s:
            M[s]=base
            continue

        ids=np.arange(1<<d,dtype=np.int32)
        pre=np.zeros((d+1,len(ids)),dtype=np.int16)
        for j in range(1,d+1): pre[j]=pre[j-1]+((ids>>(j-1))&1)
        rank=pre[-1]
        peak=np.max(2*pre-np.arange(d+1)[:,None],axis=0)
        cells=[(a,b) for a in range(s) for b in range(s-a)]
        T=np.array([[C(x,k) for k in range(s+1)] for x in range(m+1)],dtype=np.int64)
        allsig=list(signatures(s))
        leftmost={(a,e):(1<<(2*a+e))-1 for a in range(s) for e in range(4)}
        allcaps=np.empty((len(allsig),len(cells)),dtype=np.int64)
        for col,(a,b) in enumerate(cells):
            ids0=np.flatnonzero((peak>=2*a)&(peak>=2*rank+2*b-d))
            rank0=rank[ids0]
            full=(1<<len(ids0))-1
            byseed={}
            for (c,e),S in leftmost.items():
                k=2*c+e
                byseed[c,e]=bits((pre[k,ids0]>=a+c)&
                                  (d-k-rank0+pre[k,ids0]>=b+s-1-c))
            H=K(d,2*max(a,b)) if min(a,b)==0 else int(M[s-a-b][2*a,2*b])
            inner=clique_masks(pre,ids0,a,b,d) if a+b>=s-2 else None
            if inner is not None: H=min(H,max(k.bit_count() for k in inner))
            rkbits=[bits(rank0==2*a+e) for e in range(4)] if a+b==s-1 else []
            memo={}
            for i,sig in enumerate(allsig):
                if rkbits:
                    ok=sum(rkbits[e] for c,e in sig if c==a)
                else:
                    ok=full
                for seed in sig: ok &= byseed[seed]
                if ok not in memo:
                    memo[ok]=(min(H,ok.bit_count()) if inner is None else
                              min(H,max((ok&g).bit_count() for g in inner)))
                allcaps[i,col]=memo[ok]
        assert np.all(allcaps>=0)
        aa,bb=np.array(cells).T

        # A signature is impossible unless the outer blocks can realize
        # its extremal omission and inclusion counts. Keep these conditions
        # when removing dominated boxes.
        candidates=[]
        for i,sig in enumerate(allsig):
            mp=max((a for a,e in sig),default=0)
            mq=max((s-1-a for a,e in sig),default=0)
            candidates.append((i,mp,mq))
        keep=[]
        for i,mp,mq in sorted(candidates,key=lambda x:(-int(allcaps[x[0]].sum()),
                                                         x[1]+x[2],x)):
            if not any(up<=mp and uq<=mq and np.all(allcaps[j]>=allcaps[i])
                       for j,up,uq in keep):
                keep.append((i,mp,mq))

        def tree(h):
            f={}
            for k in range(s,-1,-1):
                for u in range(k+1):
                    v=k-u
                    nx,ny=m-u+1,m-v+1
                    tab=T[:nx,:s+1-u]@h[u:,v:]@T[:ny,:s+1-v].T
                    if k<s:
                        rhs=M[s-k][2*u:2*u+nx,2*v:2*v+ny] if k else R
                        tab=np.minimum(tab,rhs)
                        left,right=f[u+1,v],f[u,v+1]
                        ds=np.zeros_like(tab)
                        ds[:,1:]=np.cumsum(right,axis=1,dtype=np.int64)
                        assert np.all(ds>=0)
                        for x in range(nx):
                            if x: tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                            tab[x]=ds[x]+np.minimum.accumulate(tab[x]-ds[x])
                    f[u,v]=tab
            return f[0,0]
        H=np.zeros((s+1,s+1),dtype=np.int64)
        H[aa,bb]=allcaps.max(axis=0)
        assert sum(C(m,a)*C(m,b)*int(H[a,b]) for a,b in cells)<2**60
        generic=tree(H)
        ub=np.zeros_like(base)
        target=[]
        trees=0
        for i,mp,mq in keep:
            h=np.zeros_like(H)
            h[aa,bb]=allcaps[i]
            z=np.minimum(generic,T@h@T.T)
            # Cheap first: there is no need to improve a branch already
            # dominated by the current proven upper envelope and benchmark.
            if (np.any(z[mp:,mq:]>np.maximum(ub,base)[mp:,mq:])
                    and time.monotonic()-start<225):
                z=tree(h)
                trees+=1
            ub[mp:,mq:]=np.maximum(ub[mp:,mq:],z[mp:,mq:])
            if mp<=4 and mq<=4: target.append((int(z[4,4]),allsig[i]))
        ub=np.minimum(ub,ub.T)
        M[s]=np.minimum(R,np.maximum(base,ub))
        domain=np.triu(np.ones(base.shape,dtype=bool));domain[:2]=False
        live=int(np.count_nonzero(domain&(M[s]>base)))
        stream.write(json.dumps([s,cells,[[allsig[i],mp,mq,allcaps[i].tolist()]
                                          for i,mp,mq in keep]],separators=(",",":"))+"\n")
        tables[f"M{s}"]=M[s];tables[f"Z{s}"]=ub
        print("slack",d,"rank signatures",len(allsig),"nondominated boxes",len(keep),
              "adaptive trees",trees,"unresolved",live,
              "elapsed",round(time.monotonic()-start,1),flush=True)

live=[(p,q) for q in range(2,84) for p in range(2,q+1) if M[8][p,q]>base[p,q]]
print("Rectangle 3403: certified products",3403-len(live),"residual",len(live),
      "max surviving q",max((q for p,q in live),default=0),
      "target zero-top upper",int(ub[4,4]),"target B",int(base[4,4]))
print("Target hardest retained signatures (a,e), k=2a+e:",sorted(target,reverse=True)[:5])
(out/"residual.json").write_text(json.dumps(live,separators=(",",":")))
np.savez_compressed(out/"integer-dual-tables.npz",**tables)
print("Archive",str(out))
```
