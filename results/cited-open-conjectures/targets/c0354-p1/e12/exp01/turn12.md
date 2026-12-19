```python
from math import comb
from functools import lru_cache, cache
from itertools import product
from collections import Counter
from pathlib import Path
import tempfile, gzip, json, time, hashlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-corridor17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def K(n,t):
    if not t:
        return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*sum(C(n-e,i) for i in range(r+1))

@cache
def U(n,k,t):
    if not 0<=k<=n or t>k:
        return 0
    if t<=max(0,2*k-n):
        return C(n,k)
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

# Upper bound for a uniform t-intersecting family with f(j)>=z at
# specified cuts. All restrictions are preserved by left shifting.
def canonical(n,k,cuts):
    z={}
    for j,v in cuts:
        if v>min(j,k):
            return None
        if v>max(0,k+j-n):
            z[j]=max(z.get(j,0),v)
    return tuple(sorted((j,v) for j,v in z.items() if not any(
        l!=j and w-max(0,l-j)>=v for l,w in z.items())))

def cap(n,k,t,cuts):
    if not 0<=k<=n or t>k:
        return 0
    key=canonical(n,k,cuts)
    return 0 if key is None else corridor(n,k,max(0,t),key)

@lru_cache(maxsize=350000)
def corridor(n,k,t,cuts):
    upper=U(n,k,t)
    if not cuts or not upper:
        return upper
    t=0 if t<=max(0,2*k-n) else t
    # In a nontrivial shifted uniform family, removing the last coordinate
    # preserves t in BOTH fibers: otherwise shift the last common point
    # to a missing earlier point. Reverse-complement gives the first-bit
    # rule, preserving z=n-2k+t instead. Once t or z hits zero, use the
    # unrestricted count. The reflection principle counts all bit orders
    # up to this first hit, without enumerating their words.
    j,z=cuts[0]
    left=0
    for i in range(max(z,k+j-n),min(k,j)+1):
        ways=C(j,i)
        t1=t+j-2*i
        hit=ways if t==0 or t1<=0 else C(j,i-t)
        rest=tuple((u-j,v-i) for u,v in cuts[1:])
        if hit:
            left+=hit*cap(n-j,k-i,0,rest)
        if ways>hit:
            left+=(ways-hit)*cap(n-j,k-i,t1,rest)
    upper=min(upper,left)
    if not t or not upper:
        return upper
    j,z=cuts[-1]
    h=n-j
    zeros=n-2*k+t
    right=0
    for i in range(max(0,k-j),min(h,k-z)+1):
        ways=C(h,i)
        hit=ways if zeros+2*i-h<=0 else C(h,i+zeros)
        if hit:
            right+=hit*cap(j,k-i,0,cuts[:-1])
        if ways>hit:
            right+=(ways-hit)*cap(j,k-i,t,cuts[:-1])
    return min(upper,right)

# Verify the batched reflection bounds against bit-by-bit peeling.
@cache
def oneend(n,k,t,j,z,side):
    if not 0<=k<=n or t>k or z>min(k,j):
        return 0
    if j in (0,n):
        return U(n,k,t)
    if t<=max(0,2*k-n):
        return sum(C(j,i)*C(n-j,k-i) for i in range(z,k+1))
    if side==0:
        return (oneend(n-1,k,t+1,j-1,z,side)+
                oneend(n-1,k-1,t-1,j-1,max(0,z-1),side))
    return oneend(n-1,k,t,j,z,side)+oneend(n-1,k-1,t,j,z,side)

for n in range(3,10):
    for k in range(1,n):
        for t in range(max(1,2*k-n+1),k+1):
            for j in range(1,n):
                for v in range(max(0,k+j-n)+1,min(j,k)+1):
                    assert cap(n,k,t,((j,v),)) == min(
                        U(n,k,t),*(oneend(n,k,t,j,v,s) for s in (0,1)))
print("reflection counts checked against single-bit recursion",flush=True)

# Exact joint-deletion min-cut on one filtered uniform slice. Unlike
# requiring entire cells in the family, quotienting THIS relaxation
# loses nothing: the union of optimal closures is optimal and invariant.
# Return an actual feasible flow to certify the bound on arbitrary
# partial cells. Outsiders can be taken from anywhere in the corridor.
flowcert={}
def orbitcut(n,k,t,cuts):
    key=(n,k,t,cuts)
    if key in flowcert:
        return flowcert[key][0]
    digs=[0]+[j for j,z in cuts]+[n]
    m=tuple(y-x for x,y in zip(digs,digs[1:]))
    cells=[]
    def gen(head,need):
        i=len(head)
        if i==len(m)-1:
            if 0<=need<=m[i]:
                cells.append(head+(need,))
            return
        prev=k-need
        for g in range(max(0,need-sum(m[i+1:]),cuts[i][1]-prev),min(need,m[i])+1):
            gen(head+(g,),need-g)
    gen((),k)
    if not cells or len(cells)>750 or t<=max(0,2*k-n):
        return cap(n,k,t,cuts)
    D=np.array(cells,np.int16)
    W=np.array([np.prod([C(z,g) for z,g in zip(m,x)],dtype=np.int64)
                for x in cells],np.int64)
    acc=D.cumsum(axis=1)
    choices=[]
    for ij,j in enumerate(digs[1:-1]):
        p0=(2*acc[:,ij]>=t+j)
        if p0.any() and not p0.all():
            choices.append((int(W[p0].sum()),ij,p0))
    if not choices or int(W.sum())>=2**30:
        return cap(n,k,t,cuts)
    _,ij,P=max(choices,key=lambda op:op[0])
    I,J=np.flatnonzero(~P),np.flatnonzero(P)
    edges=np.maximum(0,D[I,None,:]+D[J][None,:,:]-m).sum(axis=2)<t
    u,v=np.nonzero(edges)
    so,si=len(D),len(D)+1
    inf=min(int(W[I].sum()),int(W[J].sum()))+1
    G=csr_matrix((np.r_[W[I],W[J],np.full(len(u),inf,np.int64)],
                  (np.r_[np.full(len(I),so),J,I[u]],
                   np.r_[I,np.full(len(J),si),J[v]])),shape=(si+1,si+1))
    ff=maximum_flow(G,so,si)
    fc=ff.flow.tocoo()
    e=(fc.row<so)&(fc.col<so)&(fc.data>0)
    ii,jj,ww=fc.row[e],fc.col[e],fc.data[e].astype(np.int64)
    charged=np.zeros(len(D),np.int64)
    np.add.at(charged,ii,ww); np.add.at(charged,jj,ww)
    assert (~P[ii]).all() and P[jj].all() and (charged<=W).all()
    assert (np.maximum(0,D[ii]+D[jj]-m).sum(axis=1)<t).all()
    assert int(ww.sum())==int(ff.flow_value)
    roof=int(W.sum())-int(ww.sum())
    transfers=[[cells[i],cells[j],int(w)] for i,j,w in zip(ii,jj,ww)]
    flowcert[key]=(roof,ij,transfers)
    return roof

layers=[(a,b) for a in range(8) for b in range(8-a)]
types=[(a,b,k) for a,b in layers for k in range(2*a,18-2*b)]
tid={x:i for i,x in enumerate(types)}
N=len(types)
a,b,k=np.array(types,int).T
delta=k-a+b
lc=np.array([layers.index((a,b)) for a,b,k in types])
small={(2,14):2,(4,12):2,(6,10):2,(8,8):2,(2,12):30,(4,10):26,
       (6,8):22,(2,10):212,(4,8):158,(6,6):162,(2,8):940,(4,6):784}
def H0(a,b):
    s,t=sorted((2*a,2*b))
    if not s:
        return K(17,t)
    return small.get((s,t),min(2*sum(C(16,j) for j in range(9-a-b)),
                               K(17,s)*K(17,t)//(1<<17)))
H=[H0(a,b) for a,b in layers]
base=[]
for h,cap0 in enumerate(H):
    base.append(([(int(i),1) for i in np.flatnonzero(lc==h)],cap0))
for i,(A,B,j) in enumerate(types):
    for reverse in (False,True):
        k0=17-j if reverse else j
        e=B if reverse else A
        need=max(2*e,2*k0-17+2*(A if reverse else B))
        idx=tid.get((A,B-1,j) if reverse else (A-1,B,j))
        if idx is not None:
            base.append(([(i,1),(idx,-1)],0))
        for step in range(1,e+1):
            idx=tid.get((A,B-step,j+step) if reverse else (A-step,B,j-step))
            if idx is not None:
                dim=2*k0-need
                base.append(([(i,C(dim,k0-step)),(idx,-C(dim,k0))],0))

S=np.arange(1<<17,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(1<<17)),np.int16)
F=np.array([pc[S&((1<<j)-1)] for j in range(18)])
peak=(2*F-np.arange(18,dtype=np.int16)[:,None]).max(axis=0)
good=[S[peak>=np.maximum(2*A,2*pc+2*B-17)] for A,B in layers]
@cache
def hist(x,y):
    ht=np.zeros((N,18,18),np.int32)
    for h,ss in enumerate(good):
        code=(pc[ss]*18+F[x,ss])*18+F[y,ss]
        w=np.bincount(code.astype(int),minlength=18**3).reshape(18,18,18)
        ix=np.flatnonzero(lc==h)
        ht[ix]=w[k[ix],::-1,::-1].cumsum(axis=1).cumsum(axis=2)[:,::-1,::-1]
    return ht

def run(p,q,seconds):
    deadline=min(start+278,time.monotonic()+seconds)
    n=p+q+17
    bench=[K(i,p)*K(n-i,q) for i in range(p,n-q+1)]
    B=max(bench)
    W=[C(p,A)*C(q,D) for A,D,j in types]
    wl=[C(p,A)*C(q,D) for A,D in layers]
    un=np.array([U(17,j,max(2*A,2*j-17+2*D)) for A,D,j in types],np.int64)
    jobs=[]
    stats=Counter()
    for R in range(min(p,7)+1):
        for T in range(min(q,7)+1):
            for x in range(2*R,18-T):
                for y in range(R,18-2*T):
                    i,j=tid.get((R,0,x)),tid.get((0,T,y))
                    if i is None or j is None:
                        continue
                    v1=a+R; v2=np.maximum(0,k+b+T+y-17)
                    ok=((a<=R)&(b<=T)&(k>=a+R)&(k<=17-b-T)&
                        ((a!=R)|(k>=x))&((b!=T)|(k<=y))&
                        (v1<=np.minimum(k,x))&(v2<=np.minimum(k,y)))
                    if not ok[i] or not ok[j]:
                        continue
                    ix=np.flatnonzero(ok)
                    hi=np.zeros(N,np.int64)
                    hi[ix]=np.minimum(un[ix],hist(x,y)[ix,v1[ix],v2[ix]])
                    if not hi[i] or not hi[j]:
                        continue
                    stats["boxes"]+=1
                    mass=np.zeros(len(H),np.int64)
                    np.add.at(mass,lc,hi)
                    coarse=sum(w*min(z,int(s)) for w,z,s in zip(wl,H,mass))
                    if coarse<=B:
                        stats["coarse"]+=1
                    else:
                        jobs.append((coarse,(R,T,x,y),hi,i,j))

    # Each lift inequality counts the entire selected trade in a rank
    # slice, with optional virtual head/tail blocks. The canonical
    # extremal witnesses force BOTH prefix barriers for every lift.
    # This applies to one clique as a whole, not independently chosen
    # optimal outside and inside subfamilies.
    param=[(0,0,p,q),(0,0,0,0)]
    for A,D in layers:
        if A<=p and D<=q:
            param.append((A,D,p-A,q-D))
            param.append((A,D,0,0))
    for m,v in ((0,q),(p,0),(2,q),(p,2),(2,2)):
        param.append((0,0,m,v))
    groups=[]
    for A,D,m,v in sorted(set(param)):
        dim=m+17+v
        pp,qq=m+2*A,v+2*D
        for z in range(18):
            ix=np.flatnonzero((delta==z)&(a>=A)&(a<=A+m)&(b>=D)&(b<=D+v))
            if not len(ix):
                continue
            rank=m+z+A-D
            t=max(pp,2*rank-dim+qq)
            co=[C(m,int(a[i])-A)*C(v,int(b[i])-D) for i in ix]
            groups.append((A,D,m,v,dim,rank,t,list(zip(map(int,ix),co))))
    allterms=[v for v,z in base]+[h[-1] for h in groups]
    rr=[];cc=[];dd=[]
    for row,vv in enumerate(allterms):
        for i,c in vv:
            rr.append(row);cc.append(i);dd.append(c)
    G=csr_matrix((dd,(rr,cc)),shape=(len(allterms),N),dtype=np.int64)
    norms=np.asarray(abs(G).max(axis=1).toarray()).ravel()
    GN=G.astype(float).multiply((1/norms)[:,None]).tocsr()
    static=[z for _,z in base]
    auditlog=[]; openboxes=[]; maxgap=0
    interesting=[]
    # Interleave the most difficult and easiest surviving boxes.
    jobs.sort(key=lambda h:-h[0])
    jobs=[j for pair in zip(jobs[:(len(jobs)+1)//2],reversed(jobs[(len(jobs)+1)//2:]+
             ([None] if len(jobs)%2 else []))) for j in pair if j is not None]
    scale=1<<34
    for coarse,tag,hi,i,j in jobs:
        if time.monotonic()>=deadline:
            openboxes.append([tag,coarse,"deferred"])
            continue
        R,T,x,y=tag
        rhs=static[:]
        keys=[]
        for A,D,m,v,dim,rank,t,terms in groups:
            req=canonical(dim,rank,((m+x,m+A+R),(m+y,rank-17+y+T+D),
                                    (m,m-R+A),(m+17,rank-T+D)))
            keys.append(None if req is None else (dim,rank,t,req))
            rhs.append(0 if req is None else corridor(dim,rank,max(0,t),req))
        lo=np.zeros(N);lo[i]=lo[j]=1
        best=coarse
        bestcert=None
        usedflow=[]
        for stage in range(2):
            scaled=np.array(rhs,dtype=float)/norms
            sol=linprog(-np.array(W,dtype=float),A_ub=GN,b_ub=scaled,
                        bounds=list(zip(lo,hi)),method="highs")
            if not sol.success:
                stats["solver-inconclusive"]+=1
                break
            dual=np.maximum(0,-sol.ineqlin.marginals/norms)
            rem=[w*scale for w in W]; const=0; cert=[]
            for row in np.flatnonzero(dual>0):
                mult=round(float(dual[row])*scale)
                if mult:
                    cert.append([int(row),mult])
                    const+=mult*rhs[row]
                    for z,c in allterms[row]:
                        rem[z]-=mult*c
            roof=(const+sum(max(0,c)*int(h) for c,h in zip(rem,hi))+
                  sum(min(0,rem[z]) for z in {i,j}))//scale
            if roof<best:
                best,bestcert=roof,cert
            if best<=B or stage or time.monotonic()>=deadline:
                break
            changed=False
            active=[row for row,mult in cert if row>=len(base)]
            for row in active:
                key=keys[row-len(base)]
                if key is None or not key[3]:
                    continue
                z=orbitcut(*key)
                if z<rhs[row]:
                    rhs[row]=z; usedflow.append([row,key,z]); changed=True
            if not changed:
                break
        if best<=B:
            stats["rank-corridor"]+=1
            auditlog.append([tag,best,bestcert,usedflow])
        else:
            stats["open-solved"]+=1
            openboxes.append([tag,best,"open"])
            maxgap=max(maxgap,best-B)
        if len(interesting)<3:
            interesting.append([tag,coarse-B,best-B])
    assert len(jobs)==len(auditlog)+len(openboxes)
    print("case",(n,p,q),"benchmark",B,"status",dict(stats),
          "all open incl. deferred",len(openboxes),"largest evaluated open gain bound",maxgap,
          "sample (box,coarse gain,audited gain)",interesting,flush=True)
    obj=dict(n=n,p=p,q=q,benchmarks=bench,scale=scale,groups=groups,
             base=base,certified=auditlog,open=openboxes,stats=dict(stats))
    raw=json.dumps(obj,separators=(",",":")).encode()
    (out/f"{p}-{q}.json.gz").write_bytes(gzip.compress(raw,mtime=0))
    print("case digest",hashlib.sha256(raw).hexdigest(),
          "elapsed",round(time.monotonic()-start,2),flush=True)

for p,q,seconds in [(4,4,110),(12,15,53),(8,10,47),(4,5,37),(2,2,23)]:
    if time.monotonic()-start>=268:
        break
    run(p,q,seconds)
with gzip.open(out/"literal-orbit-flows.json.gz","wt") as f:
    json.dump([[key,z,idx,tr] for key,(z,idx,tr) in flowcert.items()],f)
print("retained certified uniform-slice flows",len(flowcert),flush=True)
```
