```python
from functools import cache
from math import comb
from pathlib import Path
import tempfile, gzip, json, time
import numpy as np

# Couple the two highest remaining diagonals BEFORE applying partial-block
# cuts. For two layers, every compatible selection belongs to a cross
# biclique. Inside a biclique the two layer maxima can be computed separately.
out = Path(tempfile.mkdtemp(prefix="biclique-slices17-"))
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

def twin_cliques(closed):
    twins={}
    for i,adj in enumerate(closed): twins.setdefault(adj,[]).append(i)
    groups=list(twins.values())
    masks=[sum(1<<j for j in g) for g in groups]
    adj=[sum(1<<j for j,g in enumerate(groups) if m&(1<<g[0])) ^ (1<<i)
         for i,m in enumerate(twins)]
    ans=[]
    def visit(R,P,X):
        if not P:
            if not X: ans.append(sum(masks[i] for i in members(R)))
            return
        pivot=max(members(P|X),key=lambda j:(P&adj[j]).bit_count())
        for i in members(P & ~adj[pivot]):
            visit(R|1<<i,P&adj[i],X&adj[i])
            P^=1<<i
            X|=1<<i
    visit(0,(1<<len(adj))-1,0)
    return ans

M={}
archive={}
tables={}
for s in range(9):
    d,m=2*s+1,91-s
    base=np.array([[B(s,p,q) for q in range(m+1)] for p in range(m+1)],dtype=np.int64)
    R=np.array([[analytic(s,p,q) for q in range(m+1)] for p in range(m+1)],dtype=np.int64)
    # Verify the separate single-top certificate at this slack and domain.
    for r in range(s+1):
        t=s-r
        X=range(2*r,m+2*r+1)
        Y=range(2*t+1,m+2*t+2)
        ub=np.outer([L(x,r) for x in X],[L(y,t) for y in Y])
        for i in range(r+1):
            ub+=np.maximum(np.outer([C(x-1,i-1) for x in X],[C(y,t+1) for y in Y]),
                           np.outer([C(x,i) for x in X],[C(y-1,t) for y in Y]))
        a,b=max(2,r),max(2,t)
        assert np.all(ub[a:,b:]<=base[a:,b:])
    if not s:
        M[s]=base
        continue
    ids=np.arange(1<<d,dtype=np.int32)
    pre=np.zeros((d+1,len(ids)),dtype=np.int16)
    for j in range(1,d+1): pre[j]=pre[j-1]+((ids>>(j-1))&1)
    peak=np.max(2*pre-np.arange(d+1)[:,None],axis=0)
    rank=pre[-1]
    layers=[(a,b) for a in range(s) for b in range(s-a)]
    deep=sorted([t for t in layers if sum(t)>=s-2],
                key=lambda t:(t[0],-t[1]))
    V={}
    H=np.zeros((s+1,s+1),dtype=np.int64)
    for a,b in layers:
        good=np.flatnonzero((peak>=2*a)&(peak>=2*rank+2*b-d))
        h=K(d,2*max(a,b)) if min(a,b)==0 else int(M[s-a-b][2*a,2*b])
        H[a,b]=min(h,len(good))
        if (a,b) in deep: V[a,b]=good
    def neighbors(i,j):
        a,b=i; c,f=j
        vi,vj=V[i],V[j]
        pj=pre[:,vj]-np.arange(d+1,dtype=np.int16)[:,None]
        return [bits(np.max(pj+pre[:,x,None],axis=0) >=
                     np.maximum(a+c,rank[x]+rank[vj]+b+f-d)) for x in vi]
    inner={i:twin_cliques(neighbors(i,i)) for i in deep}
    for i in deep:
        assert max(x.bit_count() for x in inner[i])<=H[i]
        H[i]=max(x.bit_count() for x in inner[i])
    top=[i for i in deep if sum(i)==s-1]
    labels=[i for i in top for _ in V[i]]
    offsets=np.cumsum([0]+[len(V[i]) for i in top]).tolist()
    closed=[]
    for i in top:
        nb=[neighbors(i,j) for j in top]
        closed.extend(sum(g[k]<<o for g,o in zip(nb,offsets)) for k in range(len(V[i])))
    tc=twin_cliques(closed)
    hist=set(tuple(((c>>o)&((1<<(e-o))-1)).bit_count()
                   for o,e in zip(offsets,offsets[1:])) for c in tc)
    th=[]
    for h in sorted(hist,key=sum,reverse=True):
        if not any(all(a<=b for a,b in zip(h,v)) for v in th): th.append(h)

    paircert=[]
    exact=0
    pairh={}
    for i0,i in enumerate(deep):
        for j0 in range(i0+1,len(deep)):
            j=deep[j0]
            N=neighbors(i,j)
            full=(1<<len(V[j]))-1
            by={}
            for k,nb in enumerate(N): by[nb]=by.get(nb,0)|(1<<k)
            # If the concept lattice grows large, ignore selected cross
            # constraints (never add any). The resulting histogram is then
            # a certified outer bound, not an asserted exact frontier.
            concepts={full}
            ignored=0
            included=[]
            for nb,g in sorted(by.items(),key=lambda z:-(full^z[0]).bit_count()*z[1].bit_count()):
                added={m&nb for m in concepts}
                if len(concepts|added)>512:
                    ignored|=g
                else:
                    concepts.update(added)
                    included.append((nb,g))
            exact+=int(not ignored)
            maxima={}
            for right in concepts:
                left=ignored
                for nb,g in included:
                    if not (right&~nb): left|=g
                x=max((left&c).bit_count() for c in inner[i])
                y=max((right&c).bit_count() for c in inner[j])
                maxima[x]=max(maxima.get(x,0),y)
            hull=[]
            ymax=-1
            for x,y in sorted(maxima.items(),reverse=True):
                if y>ymax:
                    hull.append((x,y)); ymax=y
            assert max(x for x,y in hull)==H[i] and max(y for x,y in hull)==H[j]
            pairh[i0,j0]=hull
            paircert.append([i,j,not ignored,len(concepts),hull])
    archive[s]={"pairs":paircert,"top_hist":th}

    T=np.array([[C(x,k) for k in range(s+1)] for x in range(m+1)],dtype=np.int64)
    assert sum(C(m,a)*C(m,b)*int(H[a,b]) for a,b in layers)<2**60
    joint={}
    for u,v in [(a,b) for a in range(s+1) for b in range(s-a+1)]:
        nx,ny=m-u+1,m-v+1
        fullbox=T[:nx,:s+1-u]@H[u:,v:]@T[:ny,:s+1-v].T
        active=[k for k,(a,b) in enumerate(deep) if a>=u and b>=v]
        W={k:np.outer(T[:nx,deep[k][0]-u],T[:ny,deep[k][1]-v]) for k in active}
        # Disjoint layer pairs may charge their losses simultaneously.
        # An interval DP finds the best noncrossing matching of such pairs,
        # separately at each integer slice weight. No deficit is counted twice.
        empty=np.zeros_like(fullbox)
        dp={}
        for i in reversed(range(len(active))):
            a=active[i]
            for j in range(i+1,len(active)):
                val=dp.get((i+1,j),empty)
                b=active[j]
                hull=pairh[a,b]
                pen=None
                for x,y in hull:
                    z=(int(H[deep[a]])-x)*W[a]+(int(H[deep[b]])-y)*W[b]
                    pen=z if pen is None else np.minimum(pen,z)
                dp[i,j]=np.maximum(val,pen+dp.get((i+1,j-1),empty))
                for k in range(i+1,j):
                    dp[i,j]=np.maximum(dp[i,j],dp[i,k]+dp.get((k+1,j),empty))
        joint[u,v]=fullbox-dp.get((0,len(active)-1),empty)
    def tree(h):
        f={}
        for k in range(s,-1,-1):
            for u in range(k+1):
                v=k-u
                nx,ny=m-u+1,m-v+1
                tab=np.minimum(joint[u,v],T[:nx,:s+1-u]@h[u:,v:]@T[:ny,:s+1-v].T)
                if k<s:
                    rhs=M[s-k][2*u:2*u+nx,2*v:2*v+ny] if k else R
                    tab=np.minimum(tab,rhs)
                    left,right=f[u+1,v],f[u,v+1]
                    ds=np.zeros_like(tab)
                    ds[:,1:]=np.cumsum(right,axis=1,dtype=np.int64)
                    for x in range(nx):
                        if x: tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                        tab[x]=ds[x]+np.minimum.accumulate(tab[x]-ds[x])
                f[u,v]=tab
        return f[0,0]
    z=np.zeros_like(base)
    # Do both orientations explicitly: the bounded concept relaxation may
    # depend on which layer was put on the left.
    for h in th:
        hh=H.copy()
        for i,x in zip(top,h): hh[i]=min(hh[i],x)
        z=np.maximum(z,tree(hh))
    z=np.minimum(z,z.T)
    M[s]=np.minimum(R,np.maximum(base,z))
    domain=np.triu(np.ones(base.shape,dtype=bool));domain[:2]=False
    assert np.all(M[s]>=base)
    tables[f"M{s}"]=M[s];tables[f"Z{s}"]=z
    print("slack",d,"exact pair hulls",exact,"/",len(pairh),
          "top branches",len(th),"unresolved",int(np.count_nonzero(domain&(M[s]>base))),
          "elapsed",round(time.monotonic()-start,1),flush=True)

live=[(p,q) for q in range(2,84) for p in range(2,q+1) if M[8][p,q]>base[p,q]]
print("Rectangle 3403: certified products",3403-len(live),"residual",len(live),
      "max q",max((q for p,q in live),default=0),
      "target zero-top upper",int(z[4,4]),"target B",int(base[4,4]))
print("Target cross-layer cap frontiers:",
      [r for r in archive[8]["pairs"] if r[0]==(3,3) and r[1] in ((3,4),(4,2),(4,3))])
with gzip.open(out/"pair-frontiers.json.gz","wt") as f: json.dump(archive,f,separators=(",",":"))
np.savez_compressed(out/"integer-duals.npz",**tables)
(out/"residual.json").write_text(json.dumps(live,separators=(",",":")))
print("Archive",str(out))
```
