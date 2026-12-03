```python
from functools import cache, lru_cache
from itertools import product
from math import comb
from pathlib import Path
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog

# Apply the proposed partial-block cuts a second time INSIDE each trace
# layer. Compute the RHS from independent smaller instances. In each
# occupied-rank branch also bound each fixed pattern's individual ranks
# before summing its counts. Then use ordinary slice LP duals on the
# remaining outer branches. No product lower bound is used as an upper.
start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="nested-slice17-"))
proof = gzip.open(out/"certificates.jsonl.gz","wt")
def save(obj):
    proof.write(json.dumps(obj,separators=(",",":"))+"\n")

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

@cache
def uniform(n,p,q,k):
    if not p<=k<=n-q: return 0
    t=max(p,2*k-n+q)
    if t<=max(0,2*k-n): return C(n,k)
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range(min(k-t,(n-t)//2)+1))

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def members(b):
    while b:
        h=b&-b
        yield h.bit_length()-1
        b-=h

def signatures(s):
    yield ()
    for l in range(s):
        for r in range(l,min(s,l+4)):
            h=4-(r-l)
            for ms in product(*(range(int(a in (l,r)),1<<h) for a in range(l,r+1))):
                yield tuple((a,r-a+j) for a,mask in zip(range(l,r+1),ms)
                            for j in members(mask))

def cliques(pre,ids,a,b,d):
    v=pre[:,ids]
    shifted=v-np.arange(d+1,dtype=np.int16)[:,None]
    twins={}
    for i in range(len(ids)):
        mask=bits(np.max(shifted+v[:,i,None],axis=0)>=
                  np.maximum(2*a,v[-1]+v[-1,i]+2*b-d))
        assert mask>>i&1
        twins.setdefault(mask,[]).append(i)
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
        for i in members(P & ~adj[pivot]):
            visit(R|1<<i,P&adj[i],X&adj[i])
            P^=1<<i
            X|=1<<i
    visit(0,(1<<len(adj))-1,0)
    return ans

M={}
tables={}
for s in range(9):
    d,m=2*s+1,91-s
    base=np.array([[B(s,p,q) for q in range(m+1)] for p in range(m+1)],dtype=np.int64)
    R=np.array([[analytic(s,p,q) for q in range(m+1)] for p in range(m+1)],dtype=np.int64)
    for r in range(s+1):
        t=s-r
        X=range(2*r,m+2*r+1)
        Y=range(2*t+1,m+2*t+2)
        h=np.outer([L(x,r) for x in X],[L(y,t) for y in Y])
        for i in range(r+1):
            h+=np.maximum(np.outer([C(x-1,i-1) for x in X],[C(y,t+1) for y in Y]),
                          np.outer([C(x,i) for x in X],[C(y-1,t) for y in Y]))
        a,b=max(2,r),max(2,t)
        assert np.all(h[a:,b:]<=base[a:,b:])
    if not s:
        M[s]=base
        continue

    ids=np.arange(1<<d,dtype=np.int32)
    pre=np.zeros((d+1,len(ids)),dtype=np.int16)
    for j in range(1,d+1): pre[j]=pre[j-1]+((ids>>(j-1))&1)
    peak=np.max(2*pre-np.arange(d+1)[:,None],axis=0)
    cells=[(a,b) for a in range(s) for b in range(s-a)]
    aa,bb=np.array(cells).T
    sig=list(signatures(s))
    caps=np.empty((len(sig),len(cells)),dtype=np.int64)
    improvements=0
    for col,(a,b) in enumerate(cells):
        p0,q0=2*a,2*b
        ids0=np.flatnonzero((peak>=p0)&(peak>=2*pre[-1]+q0-d))
        rank=pre[-1,ids0]
        allbits=(1<<len(ids0))-1
        seed={}
        for c in range(s):
            for e in range(4):
                k=2*c+e
                z=pre[k,ids0]
                seed[c,e]=bits((z>=a+c)&(d-k-rank+z>=b+s-1-c))
        h=K(d,max(p0,q0)) if not min(a,b) else int(M[s-a-b][p0,q0])
        inner=cliques(pre,ids0,a,b,d) if a+b>=s-2 else None
        rmask=[bits(rank==2*a+e) for e in range(4)] if a+b==s-1 else []
        # For a fixed inner pattern, the rank is k-(i-u)-v. Binomial
        # multiplicity is applied to the bound, NOT to the filtered pool:
        # the individual patterns can have different numbers of available traces.
        partitions=[]
        if inner is None:
            for i,j in sorted({(x,y) for x in (0,a,p0) for y in (0,b,q0)}):
                groups=[]
                omitted=i-pre[i,ids0]
                included=rank-pre[d-j,ids0]
                for u,v in set(zip(omitted.tolist(),included.tolist())):
                    keep=(omitted==u)&(included==v)
                    group=bits(keep)
                    p1,q1=p0-i+2*u,q0-j+2*v
                    m1=d-i-j
                    t1=s-a-b-u-v
                    assert t1>=0
                    mult=C(i,u)*C(j,v)
                    H1=(h if i+j==0 else int(M[t1][p1,q1]))
                    byrank=[]
                    for k in np.unique(rank[keep]):
                        kk=int(k)
                        hh=mult*uniform(m1,p1,q1,kk-i+u-v)
                        rr=bits(keep & (rank==kk))
                        if hh<rr.bit_count(): byrank.append((rr,hh))
                    if mult*H1<group.bit_count() or byrank:
                        groups.append((group,mult*H1,byrank))
                if groups: partitions.append(groups)
        memo={}
        for n0,ss in enumerate(sig):
            v=sum(rmask[e] for c,e in ss if a==c) if rmask else allbits
            for key in ss: v &= seed[key]
            if v not in memo:
                size=v.bit_count()
                old=min(size,h)
                val=old
                if inner is not None:
                    val=min(val,max((v&cl).bit_count() for cl in inner))
                else:
                    for part in partitions:
                        loss=0
                        for mask,limit,rks in part:
                            loss+=max(0,(v&mask).bit_count()-limit,
                                      sum(max(0,(v&rr).bit_count()-hh) for rr,hh in rks))
                        val=min(val,size-loss)
                    improvements+=int(val<old)
                assert val>=0
                memo[v]=val
            caps[n0,col]=memo[v]

    req=[(max((a for a,e in ss),default=0),
          max((s-1-a for a,e in ss),default=0)) for ss in sig]
    keep=[]
    for i in sorted(range(len(sig)),key=lambda i:(-int(caps[i].sum()),sum(req[i]),i)):
        p,q=req[i]
        if not any(req[j][0]<=p and req[j][1]<=q and np.all(caps[j]>=caps[i])
                   for j in keep):
            keep.append(i)
    cap=caps[keep].copy()
    req=[req[i] for i in keep]
    save(["caps",s,cells,[[sig[i],bounds,caps[i].tolist()] for i,bounds in zip(keep,req)]])
    T=np.array([[C(x,k) for k in range(s+1)] for x in range(m+1)],dtype=np.int64)
    assert sum(C(m,a)*C(m,b)*int(h) for (a,b),h in zip(cells,cap.max(axis=0)))<2**60
    def tree(cp):
        H=np.zeros((s+1,s+1),dtype=np.int64); H[aa,bb]=cp
        f={}
        for k in range(s,-1,-1):
            for u in range(k+1):
                v=k-u
                nx,ny=m-u+1,m-v+1
                tab=T[:nx,:s+1-u]@H[u:,v:]@T[:ny,:s+1-v].T
                if k<s:
                    rh=M[s-k][2*u:2*u+nx,2*v:2*v+ny] if k else R
                    tab=np.minimum(tab,rh)
                    left,right=f[u+1,v],f[u,v+1]
                    ds=np.zeros_like(tab)
                    ds[:,1:]=np.cumsum(right,axis=1,dtype=np.int64)
                    assert np.all(ds>=0)
                    for x in range(nx):
                        if x: tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                        tab[x]=ds[x]+np.minimum.accumulate(tab[x]-ds[x])
                f[u,v]=tab
        return f[0,0]
    branch=np.stack([tree(cp) for cp in cap])
    for i,(p,q) in enumerate(req):
        branch[i,:p,:]=0
        branch[i,:,:q]=0
    z=np.minimum(branch.max(axis=0),branch.max(axis=0).T)
    z=np.minimum(z,R)
    domain=np.triu(np.ones(base.shape,dtype=bool));domain[:2]=False
    before=int(np.count_nonzero(domain&(z>base)))
    solved=ndual=0
    @lru_cache(maxsize=40000)
    def row(tag):
        x,y,u,v=tag
        return tuple(C(x,a-u)*C(y,b-v) for a,b in cells)
    def height(t):
        x,y,u,v=t
        return int(M[s-u-v][x+2*u,y+2*v]) if u+v else int(z[x,y])
    warm={}
    stage_start=time.monotonic()
    budget={1:1,2:2,3:5,4:7,5:14,6:22,7:41,8:108}[s]
    for q in range(2,m+1):
        for p in range(2,q+1):
            goal=int(base[p,q])
            if z[p,q]<=goal: continue
            prev=int(z[p,q])
            ub=np.minimum(branch[:,p,q],prev)
            ub=np.minimum(ub,min(int(z[p-1,q])+int(M[s-1][p+1,q]),
                                 int(z[p,q-1])+int(M[s-1][p,q+1])))
            if ub.max()>goal and time.monotonic()-stage_start<budget and time.monotonic()-start<246:
                w=[C(p,a)*C(q,b) for a,b in cells]
                maxbox=sum(wi*int(h) for wi,h in zip(w,cap.max(axis=0)))
                den=1<<min(24,max(0,60-maxbox.bit_length()))
                active={}
                for u,v in cells:
                    nx,ny=p-u+1,q-v+1
                    if min(nx,ny)<=0: continue
                    for x,y in ((nx-1,ny-1),(0,ny-1),(nx-1,0),(0,0)):
                        if (x,y,u,v)!=(p,q,0,0): active[x,y,u,v]=None
                active[p-1,q,0,0]=None;active[p,q-1,0,0]=None
                for loc in ((p-1,q),(p,q-1)):
                    for t in warm.get(loc,()):
                        if t!=(p,q,0,0): active[t]=None
                tested=set()
                for it in range(12):
                    live=[i for i in np.flatnonzero(ub>goal) if int(i) not in tested]
                    if not live: break
                    i=int(max(live,key=lambda i:ub[i]))
                    if time.monotonic()-stage_start>=budget or time.monotonic()-start>=246: break
                    cp=cap[i]
                    tags=list(active)
                    hh=[height(t) for t in tags]
                    scale=np.maximum(1,hh)
                    A=np.array([row(t) for t in tags],dtype=float)*cp/scale[:,None]
                    res=linprog(-np.asarray(w,dtype=float)*cp/goal,A_ub=A,b_ub=hh/scale,
                                bounds=(0,1),method="highs-ds")
                    assert res.success,res.message
                    solved+=1
                    ds=[(t,round(float(v)*goal*den/int(sc)))
                        for t,v,sc in zip(tags,-res.ineqlin.marginals,scale) if v>0]
                    ds=[(t,n) for t,n in ds if n>0]
                    warm[p,q]=[t for t,n in ds]
                    cost=sum(n*height(t) for t,n in ds)
                    if cost<=den*maxbox:
                        cover=[0]*len(w)
                        for t,n in ds:
                            for l,c in enumerate(row(t)): cover[l]+=n*c
                        deficits=np.array([max(0,den*wi-c) for wi,c in zip(w,cover)],dtype=np.int64)
                        new=(cost+cap@deficits)//den
                        if np.any(new<ub):
                            ub=np.minimum(ub,new)
                            save(["dual",s,p,q,den,ds])
                            ndual+=1
                    if ub[i]<=goal: continue
                    counts=np.zeros((s+1,s+1),dtype=float)
                    counts[aa,bb]=cp*res.x
                    bad=[]
                    for u,v in cells:
                        nx,ny=p-u+1,q-v+1
                        if min(nx,ny)<=0: continue
                        sub=(M[s-u-v][2*u:2*u+nx,2*v:2*v+ny] if u+v else z[:nx,:ny])
                        lhs=T[:nx,:s+1-u]@counts[u:,v:]@T[:ny,:s+1-v].T
                        err=(lhs-sub)/np.maximum(1,sub)
                        if not(u or v): err[-1,-1]=0
                        pos=int(err.argmax())
                        x,y=divmod(pos,ny)
                        t=(x,y,u,v)
                        if err[x,y]>1e-8 and t not in active: bad.append((err[x,y],t))
                    if bad:
                        active.update(dict.fromkeys(t for _,t in sorted(bad,reverse=True)[:12]))
                    else:
                        tested.add(i)
                        # A single genuinely live branch prevents exclusion
                        # of this pair. Keep the independent upper for other
                        # branches, rather than spending the sweep on them.
                        if ub[i]>=ub.max()-1: break
            z[p,q]=z[q,p]=int(ub.max())
    M[s]=np.minimum(R,np.maximum(base,z))
    assert np.all(M[s]>=base) and np.array_equal(M[s],M[s].T)
    tables[f"M{s}"]=M[s];tables[f"Z{s}"]=z
    print("slack",d,"inner-box improvements",improvements,"rank branches",len(keep),
          "live before/after LP",before,int(np.count_nonzero(domain&(M[s]>base))),
          "LP solves",solved,"saved exact duals",ndual,"elapsed",
          round(time.monotonic()-start,1),flush=True)

live=[(p,q) for q in range(2,84) for p in range(2,q+1) if M[8][p,q]>base[p,q]]
print("Rectangle 3403: certified products",3403-len(live),"residual",len(live),
      "largest surviving q",max((q for p,q in live),default=0),
      "target zero-top certified upper",int(z[4,4]),"B",int(base[4,4]),flush=True)
print("Residual p by q as inclusive runs:",flush=True)
for q in sorted({q for p,q in live}):
    runs=[]
    for p,qq in live:
        if q!=qq: continue
        if runs and runs[-1][1]==p-1: runs[-1][1]=p
        else: runs.append([p,p])
    print(q,runs)
proof.close()
np.savez_compressed(out/"tables.npz",**tables)
(out/"residual.json").write_text(json.dumps(live,separators=(",",":")))
print("Archive",str(out),"elapsed",round(time.monotonic()-start,1),flush=True)
```
