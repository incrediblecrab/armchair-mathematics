```python
from math import comb
from functools import cache
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time, hashlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-lift17-", dir="."))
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
    r,e = divmod(n-t,2)
    return (1 << e)*L(n-e,r)

@cache
def uniform(n,k,t):
    if t <= max(0,2*k-n):
        return C(n,k)
    if t > k:
        return 0
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

def products(d,p,q):
    return [2*L(p+2*r,r)*L(q+d-1-2*r,(d-1)//2-r)
            for r in range((d+1)//2)]

@cache
def one(d,p,q,r):
    t = d//2-r
    m,v = p+2*r,q+2*t+1
    return (L(m,r)*L(v,t)+sum(max(C(m,h)*C(v-1,t),C(m-1,h-1)*C(v,t+1))
                                for h in range(r+1)))

# All small-slack upper bounds used by the lifting inequalities are
# independently generated here. No unreplayed small-slack optimum is used.
templates = {}
@cache
def upper(d,p,q):
    if p>q:
        return upper(d,q,p)
    n = d+p+q
    if p == 0:
        return K(n,q)
    if p == 1:
        return K(n-1,q)
    if d == 1:
        return 2
    s=d//2
    B=max(products(d,p,q))
    cap=K(n,p)*K(n,q)//(1<<n)
    layers,A,owner=templates[d]
    w=np.array([C(p,a)*C(q,b) for a,b in layers],np.int64)
    assert sum(int(x)*int(v) for x,v in zip(w,A.max(axis=0)))<2**63
    z=int((A@w)[(owner[:,0]<=p)&(owner[:,1]<=q)].max(initial=0))
    single=max((max(one(d,p,q,r),one(d,q,p,s-r))
                for r in range(max(0,s-q),min(p,s)+1)),default=0)
    return min(cap,max(B,single,z))

def template(d):
    s=d//2
    layers=[(a,b) for a in range(s) for b in range(s-a)]
    H=[upper(d-2*a-2*b,2*a,2*b) if a+b else 1<<d for a,b in layers]
    S=np.arange(1<<d,dtype=np.int32)
    pc=np.fromiter((i.bit_count() for i in range(1<<d)),np.int16)
    F=np.array([pc[S&((1<<j)-1)] for j in range(d+1)])
    peak=(2*F-np.arange(d+1,dtype=np.int16)[:,None]).max(axis=0)
    order=sorted([(a,b,k) for a,b in layers for k in range(2*a,d+1-2*b)],
                 key=lambda x:(-x[0]-x[1],abs(2*x[2]-d),abs(x[0]-x[1]),x))
    pos={x:i for i,x in enumerate(order)}
    A=np.zeros((len(order),len(layers)),np.int64)
    for i,(a,b) in enumerate(layers):
        good=S[peak>=np.maximum(2*a,2*pc+2*b-d)]
        k=pc[good]
        for j in range(d+1):
            hist=np.bincount((k*(d+1)+F[j,good]).astype(int),
                             minlength=(d+1)**2).reshape(d+1,d+1)
            hist=hist[:,::-1].cumsum(axis=1)[:,::-1]
            for f,(aa,bb,jj) in enumerate(order):
                if jj!=j:
                    continue
                z=0
                for l in range(2*a,d+1-2*b):
                    if pos[a,b,l]<f:
                        continue
                    u=max(a+aa,j+l+b+bb-d)
                    if u<=min(j,l):
                        z+=min(int(hist[l,u]),uniform(d,l,max(2*a,2*l+2*b-d)))
                A[f,i]=min(z,H[i])
    templates[d]=layers,A,np.array(order,np.int16)

for d0 in range(3,18,2):
    template(d0)
print("independent cap templates:",[(d,len(t[1])) for d,t in templates.items()],
      "seconds",round(time.monotonic()-start,2),flush=True)

# The new pruning inequality couples many paid and unpaid layers at once.
# Let x[a,b,k] count selected traces of rank k. Pick offsets A,B and
# attach arbitrary virtual blocks of sizes m,v. For every selected trace
# in cell (a,b,k), include EVERY realization with a-A holes in the first
# block and b-B hits in the last. Two traces of types (a,b),(c,e) have
# >=a+c common ones and >=b+e common zeros. Consequently the lifted
# family is (m+2A,v+2B), regardless of the virtual dimensions. Its
# slack is 17-2A-2B. This simultaneously prices whole groups of types
# without assuming that any two outsiders pay disjoint deletion costs.
d=17
layers=templates[d][0]
types=[(a,b,k) for a,b in layers for k in range(2*a,18-2*b)]
a,b,k=np.array(types,np.int16).T
N=len(k)
lc=np.array([layers.index((A,B)) for A,B,j in types])
H=np.array([upper(17-2*A-2*B,2*A,2*B) if A+B else 1<<17 for A,B in layers])
unif=np.array([uniform(17,j,max(2*A,2*j+2*B-17)) for A,B,j in types])
tid={x:i for i,x in enumerate(types)}
rows={}
def add(ix,co,rhs):
    vec=tuple((int(i),int(c)) for i,c in zip(ix,co) if c)
    if vec and (vec not in rows or int(rhs)<rows[vec]):
        rows[vec]=int(rhs)

for i,(A,B,j) in enumerate(types):
    for rev in (0,1):
        dim=17-j if rev else j
        e=(B if rev else A)
        t=max(2*e,2*dim-17+2*(A if rev else B))
        for step in range(1,e+1):
            opp=(A,B-step,j+step) if rev else (A-step,B,j-step)
            z=tid.get(opp)
            if z is not None:
                dim0=2*dim-t if step<=t else 17
                add([i,z],[C(dim0,dim-step),-C(dim0,dim)],0)
        z=tid.get((A,B-1,j) if rev else (A-1,B,j))
        if z is not None:
            add([i,z],[1,-1],0)

points=[(m,v) for m in (0,1,2,3,4,6,8,12,16) for v in (0,1,2,3,4,6,8,12,16)]
nsharp=nloose=0
for A,B in layers:
    dd=17-2*(A+B)
    for m,v in points:
        pp,qq=m+2*A,v+2*B
        dim=m+17+v
        ix=np.flatnonzero((a>=A)&(a<=A+m)&(b>=B)&(b<=B+v))
        if not len(ix):
            continue
        w=np.array([C(m,int(a[i])-A)*C(v,int(b[i])-B) for i in ix],np.int64)
        if pp and qq:
            ub=upper(dd,pp,qq)
            if ub==max(products(dd,pp,qq)):
                nsharp+=1
            else:
                nloose+=1
        else:
            ub=K(dim,max(pp,qq))
        add(ix,w,ub)
        rank=m-a[ix]+A+k[ix]+b[ix]-B
        for R in np.unique(rank):
            ii=rank==R
            t=max(pp,int(2*R-dim+qq))
            cap=uniform(dim,int(R),t)
            if cap<int(w[ii]@unif[ix[ii]]):
                add(ix[ii],w[ii],cap)
        # Within a single parity, puncturing one coordinate is injective.
        # Rank bands of the lifted family have even Hamming diameter at
        # most twice min(Rmax-p', n-q'-Rmin, floor(d'/2)).
        if m in (1,4,8) and v in (1,4,8):
            for parity in (0,1):
                for l in range(pp+((parity-pp)%2),dim-qq+1,2):
                    for h in range(l+2,dim-qq+1,2):
                        ii=(rank>=l)&(rank<=h)&(rank%2==parity)
                        rad=min(h-pp,dim-qq-l,dd//2)
                        if rad>=0 and 2*rad<dim-1 and ii.any():
                            cap=L(dim-1,rad)
                            if cap<int(w[ii]@unif[ix[ii]]):
                                add(ix[ii],w[ii],cap)

terms=list(rows)
rhs=np.array([rows[key] for key in terms],np.int64)
rr=[];cc=[];dd=[]
for j,key in enumerate(terms):
    for i,c in key:
        rr.append(j);cc.append(i);dd.append(c)
G=csr_matrix((np.array(dd,np.int64),(rr,cc)),shape=(len(terms),N))
norm=np.asarray(abs(G).max(axis=1).toarray()).ravel()
GN=G.astype(float).multiply((1/norm)[:,None]).tocsr()
RHS=rhs/norm
print("distinct exact lift/shift rows",len(terms),"nonzeros",G.nnz,
      "sharp / conservative lifted total bounds",nsharp,nloose,flush=True)

S=np.arange(1<<17,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(1<<17)),np.int16)
F=np.array([pc[S&((1<<j)-1)] for j in range(18)])
peak=(2*F-np.arange(18,dtype=np.int16)[:,None]).max(axis=0)
good=[S[peak>=np.maximum(2*A,2*pc+2*B-17)] for A,B in layers]
@cache
def hist(x,y):
    ht=np.zeros((N,18,18),np.int32)
    for h,ss in enumerate(good):
        z=((pc[ss]*18+F[x,ss])*18+F[y,ss]).astype(int)
        arr=np.bincount(z,minlength=18**3).reshape(18,18,18)
        ix=np.flatnonzero(lc==h)
        ht[ix]=arr[k[ix],::-1,::-1].cumsum(axis=1).cumsum(axis=2)[:,::-1,::-1]
    return ht

boxes=[]
for R in range(8):
    for T in range(8):
        for x in range(2*R,18-T):
            for y in range(R,18-2*T):
                t1=a+R
                t2=np.maximum(0,k+b+T+y-17)
                ix=np.flatnonzero((a<=R)&(b<=T)&(k>=a+R)&(k<=17-b-T)&
                      ((a!=R)|(k>=x))&((b!=T)|(k<=y))&
                      (t1<=np.minimum(k,x))&(t2<=np.minimum(k,y)))
                i,j=tid.get((R,0,x)),tid.get((0,T,y))
                if i is None or j is None or i not in ix or j not in ix:
                    continue
                caps=np.zeros(N,np.int32)
                caps[ix]=np.minimum(unif[ix],hist(x,y)[ix,t1[ix],t2[ix]])
                if caps[i] and caps[j]:
                    boxes.append(((R,T,x,y),caps,i,j))

def run(p,q,seconds):
    deadline=min(start+275,time.monotonic()+seconds)
    n=p+q+17
    split=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(split)
    weights=np.array([C(p,A)*C(q,B0) for A,B0,j in types],np.int64)
    wl=np.array([C(p,A)*C(q,B0) for A,B0 in layers],np.int64)
    todo=[]
    for tag,c,i,j in boxes:
        if tag[0]>p or tag[1]>q:
            continue
        sums=np.zeros(len(H),np.int64)
        np.add.at(sums,lc,c)
        roof=int(wl@np.minimum(H,sums))
        if roof>B:
            todo.append((roof,tag,c,i,j))
    # Separate violated valid rows; do not solve the full LP afresh
    # for every box. Every accepted bound is replayed with integers.
    scale=1<<34
    warm=set()
    pool=[]
    winners=[]
    unresolved=[]
    def audit(dual):
        rem=[int(w)*scale for w in weights]
        constant=0
        for row,y0 in dual:
            constant+=y0*int(rhs[row])
            for i,c in terms[row]:
                rem[i]-=y0*c
        return constant,rem
    def roof(d,c,i,j):
        base,rem=d
        return (base+sum(y*int(v) for y,v in zip(rem,c) if y>0)
                +sum(min(0,rem[z]) for z in {i,j}))//scale
    stats=Counter()
    for initial,tag,c,i,j in sorted(todo,key=lambda e:-e[0]):
        if time.monotonic()>=deadline:
            unresolved.append([tag,initial])
            stats["deferred"]+=1
            continue
        found=False
        for h,du in reversed(pool[-32:]):
            if roof(du,c,i,j)<=B:
                winners.append([tag,h]);stats["reuse"]+=1
                found=True
                break
        if found:
            continue
        lo=np.zeros(N);lo[i]=lo[j]=1
        active=set(warm)
        cur=initial
        for it in range(22):
            ids=np.array(sorted(active),int)
            res=linprog(-weights.astype(float),
                        A_ub=GN[ids] if len(ids) else None,
                        b_ub=RHS[ids] if len(ids) else None,
                        bounds=list(zip(lo,c)),method="highs")
            if not res.success:
                stats["solver-inconclusive"]+=1
                break
            mult=np.maximum(0,-res.ineqlin.marginals/norm[ids]) if len(ids) else []
            dual=[(int(u),round(float(y)*scale)) for u,y in zip(ids,mult) if y>0]
            dual=[(u,y) for u,y in dual if y>0]
            exact=audit(dual)
            cur=min(cur,roof(exact,c,i,j))
            if cur<=B:
                num=len(duals)
                duals.append(dual)
                winners.append([tag,num])
                pool.append((num,exact))
                stats["dual"]+=1
                warm.update(u for u,y in dual)
                break
            viol=(GN@res.x-RHS)/np.maximum(1,np.abs(RHS))
            if len(ids):
                viol[ids]=0
            inds=np.flatnonzero(viol>1e-8)
            if not len(inds):
                warm.update(u for u,y in dual)
                break
            chosen=inds[np.argsort(-viol[inds])[:100]]
            active.update(map(int,chosen))
            if time.monotonic()>=deadline:
                break
        if cur>B:
            unresolved.append([tag,cur])
            stats["uncertified"]+=1
    print("case",(n,p,q),"benchmark",B,"layer-surviving boxes",len(todo),
          "lift results",dict(stats),"open",len(unresolved),
          "maximum remaining gain bound",max((z-B for _,z in unresolved),default=0),
          "seconds",round(time.monotonic()-start,2),flush=True)
    obj=dict(n=n,p=p,q=q,split=split,scale=scale,duals=duals,
             certified_boxes=winners,open_boxes=unresolved)
    with gzip.open(out/f"{p}-{q}.json.gz","wt") as wr:
        json.dump(obj,wr)
    if not unresolved:
        print("zero-top closed without supplier restriction",p,q,flush=True)

with gzip.open(out/"rank-rows.json.gz","wt") as wr:
    json.dump([[key,int(z)] for key,z in zip(terms,rhs)],wr)
for p,q,seconds in [(4,4,73),(12,15,44),(8,10,40),(4,5,35),(5,17,26),(2,2,20)]:
    if time.monotonic()-start>266:
        break
    duals=[]
    run(p,q,seconds)
```
