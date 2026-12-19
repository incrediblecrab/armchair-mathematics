```python
from math import comb
from fractions import Fraction
from functools import cache
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-arbitrary-tail17-", dir="."))
print("certificate directory:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,t):
    r,e = divmod(n-t,2)
    return (1 << e)*sum(C(n-e,i) for i in range(r+1))

@cache
def AK(n,k,t):
    if t>k:
        return 0
    if t<=max(0,2*k-n):
        return C(n,k)
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

@cache
def eig(m,k,l,u):
    deg = sum(C(k,i)*C(m-k,l-i) for i in range(u+1))
    assert deg
    return tuple(Fraction(sum((-1)**(s-j)*C(s,j)*C(k-j,i-j)*
                     C(m-k-s+j,l-i-s+j) for i in range(u+1) for j in range(s+1)),deg)
                 for s in range(min(k,l,m-k,m-l)+1))

@cache
def rho(m,k,l,u):
    a,b=eig(m,k,l,u),eig(m,l,k,u)
    return max((x*y for x,y in zip(a[1:],b[1:])),default=Fraction(0))

@cache
def rect(m,v,k,g,l,j,h):
    return tuple((u,min(g,j,h-1-u))
                 for u in range(max(0,k+l-m),min(k,l,h-1-max(0,g+j-v))+1))

@cache
def own(m,v,k,g,h):
    mass=C(m,k)*C(v,g)
    if h>k+g:
        return 0
    bound=min(mass,AK(m+v,k+g,h))
    for u,w in rect(m,v,k,g,k,g,h):
        lam=min(x*y for x in eig(m,k,k,u) for y in eig(v,g,g,w))
        assert lam<=0 or h>k+g
        bound=min(bound,int(mass*(-lam)/(1-lam)))
    return bound

@cache
def partner(m,v,k,g,l,j,h):
    n1,n2=C(m,k)*C(v,g),C(m,l)*C(v,j)
    if h>min(k+g,l+j):
        f=np.zeros(n1+1,np.int32); f[0]=n2
        return f
    rectangles=rect(m,v,k,g,l,j,h)
    if not rectangles:
        return np.full(n1+1,n2,np.int32)
    lam=min(max(rho(m,k,l,u),rho(v,g,j,w)) for u,w in rectangles)
    a,b=lam.numerator,lam.denominator
    assert 0<=a<=b
    return np.array([n2]+[n2*a*(n1-c)//(a*n1+(b-a)*c)
                          for c in range(1,n1+1)],np.int32)

# Test the conditional occupancy bounds against every subfamily of a
# small two-block cell, computing its forbidden partners literally.
def literal_test():
    m,v=3,3
    cells={}
    for s in range(1<<(m+v)):
        cells.setdefault(((s&7).bit_count(),(s>>3).bit_count()),[]).append(s)
    checks=0
    for (k,g),X in cells.items():
        for (l,j),Y in cells.items():
            for h in range(1,min(k+g,l+j)+2):
                f=partner(m,v,k,g,l,j,h)
                nb=[sum(1<<i for i,y in enumerate(Y) if (x&y).bit_count()<h) for x in X]
                unions=[0]
                for n0 in nb:
                    unions += [x|n0 for x in unions]
                for s,z in enumerate(unions):
                    assert len(Y)-z.bit_count() <= f[s.bit_count()]
                checks+=len(unions)
    return checks
print("conditional partner bounds, literal small checks:",literal_test(),flush=True)

def run(p,q,r,seconds):
    deadline=min(start+275,time.monotonic()+seconds)
    n=p+q+17
    t=8-r
    v=q+2*t
    m=n-v
    split=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(split)
    K0=K(m,p)
    assert K0*sum(C(v,j) for j in range(t+1))==B
    M=1<<m
    masks=np.arange(M,dtype=np.int32)
    rev=np.zeros(M,np.int32)
    for i in range(m):
        rev|=((masks>>i)&1)<<(m-1-i)
    rank=np.fromiter((i.bit_count() for i in range(M)),np.int16)
    simp=np.lexsort((-rev,rank))
    idx=np.empty(M,np.int32); idx[simp]=np.arange(M)
    hood=np.arange(M+1,dtype=np.int32)
    for i in range(m):
        hood[1:]=np.maximum(hood[1:],idx[simp^(1<<i)]+1)
    hood=np.maximum.accumulate(hood)
    cross=[np.full(M+1,M,np.int32)]
    nb=np.arange(M+1,dtype=np.int32)
    for h in range(1,p+1):
        cross.append(M-nb); nb=hood[nb]
    assert int(np.flatnonzero(cross[p]>=np.arange(M+1))[-1])==K0

    # Broaden the fixed ball of turn 14 to an ARBITRARY q-union tail
    # projection. A maximum tail member Y0 of size t+e is a reference
    # set, not a symmetry assumption. All tail words y satisfy
    # |y|<=t+e and |y\Y0|<=t-e. For e=0 this is exactly the old ball.
    # Up-close on the full cube, compress on the complementary block,
    # then intersect with the cylinder over the original projection.
    # This preserves or increases cardinality, and preserves both
    # requirements. Nonempty fibers may therefore be final segments.
    def branch(e,bands,budget,until):
        y0=t+e
        v1,v2=y0,v-y0
        cells=[(k,g) for k in range(v1+1) for g in range(min(v2,t-e)+1) if k+g<=y0]
        nn=len(cells)
        size=[C(v1,k)*C(v2,g) for k,g in cells]
        ranks=[k+g for k,g in cells]
        inside=[j<=t for j in ranks]
        high=np.unique(np.r_[K0+1,np.linspace(K0+1,M,bands+1,dtype=int),
                             [K0+i for i in (2,4,8,16,32,64) if K0+i<=M],M])
        low={1}
        for z in range(1,p+1):
            low.update(int(s)+1 for s in cross[z][high] if 0<=s<K0)
        levels=np.r_[sorted(low),high].astype(np.int32)
        width=np.diff(np.r_[levels,M+1])
        ni=len(low); d=len(levels)
        base=K0*sum(w for w,i in zip(size,inside) if i)
        ids={}; th={}; benefit={}; isp={}
        node=2
        for i,s in enumerate(levels):
            req=max([0]+[p-z+1 for z in range(1,p+1) if cross[z][s]<s])
            for j,(k,g) in enumerate(cells):
                h=max(req,2*(k+g)-v+q)
                cap=own(v1,v2,k,g,h)
                isprod=bool(i<ni and inside[j])
                if isprod:
                    assert cap==size[j]
                # Threshold spacing is allowed to overvalue selected
                # counts but NEVER to overcharge a forced deletion.
                axis=np.unique(np.r_[np.arange(1,min(cap,8)+1),
                     np.linspace(1,cap,min(cap,45),dtype=int) if cap else [],
                     cap if cap else []]).astype(np.int32)
                key=i,j
                ids[key]=np.arange(node,node+len(axis),dtype=np.int32)
                th[key]=axis
                benefit[key]=int(width[i])*np.diff(np.r_[axis,cap+1]).astype(np.int64)
                isp[key]=isprod
                node+=len(axis)
        outs=sum(int(w.sum()) for key,w in benefit.items() if not isp[key])
        inf=1+outs
        if not (inf<2**31 and node<400000):
            return False,dict(deferred=True,nodes=node)
        us=[];vs=[];cs=[]
        def edge(u,v,c=inf):
            u,v=np.broadcast_arrays(np.asarray(u,np.int32),np.asarray(v,np.int32))
            if u.size:
                us.append(u.ravel());vs.append(v.ravel())
                cs.append(np.broadcast_to(np.asarray(c,np.int64),u.shape).ravel())
        def imply_le(key,other,h):
            k,g=cells[key[1]]; l,j=cells[other[1]]
            if not len(ids[key]) or not len(ids[other]):
                return
            f=partner(v1,v2,k,g,l,j,h)[th[key]]
            ix=np.searchsorted(th[other],f,side="right")
            ok=ix<len(ids[other])
            edge(ids[key][ok],ids[other][ix[ok]])
        for key,A in ids.items():
            i,j=key
            if isp[key]:
                edge(A,1,benefit[key])
                edge(A[:-1],A[1:])
                if i+1<ni:
                    edge(A,ids[i+1,j])
                continue
            edge(0,A,benefit[key]);edge(A[1:],A[:-1])
            if i>0 and not isp[i-1,j]:
                z=np.searchsorted(th[i-1,j],th[key],side="right")-1
                ok=z>=0
                edge(A[ok],ids[i-1,j][z[ok]])
            if not len(A):
                continue
            for jj in range(nn):
                if not inside[jj]:
                    continue
                qneed=ranks[j]+ranks[jj]-v+q
                if qneed>0:
                    imply_le(key,(0,jj),qneed)
                for h in range(max(1,qneed+1),p+1):
                    s=int(cross[p-h+1][levels[i]])+1
                    ii=int(np.searchsorted(levels[:ni],s))
                    if ii<ni:
                        imply_le(key,(ii,jj),h)
        G=csr_matrix((np.concatenate(cs),(np.concatenate(us),np.concatenate(vs))),
                     shape=(node,node))
        G.data=np.minimum(G.data,inf)
        del us,vs,cs
        stack=[("",())]
        log=[]; leaves=0; root=None
        while stack and len(log)<budget and time.monotonic()<until:
            path,ban=stack.pop()
            G0=G if not ban else G+csr_matrix((np.full(len(ban),inf,np.int64),
                  (ban,np.ones(len(ban),np.int32))),shape=G.shape)
            ff=maximum_flow(G0,0,1)
            R=G0-ff.flow; R.eliminate_zeros()
            reach=np.zeros(node,bool)
            reach[breadth_first_order(R,0,return_predecessors=False)]=True
            assert not reach[1]
            val=int(ff.flow_value)
            assert val==int(G0[reach][:,~reach].sum())
            upper=base+outs-val
            if root is None:
                root=upper
                print("case",(n,p,q),"max tail rank",y0,"bands",bands,
                      "nodes/arcs",node,G.nnz,"baseline loss",B-base,
                      "root gain upper bound",upper-B,flush=True)
            if upper<=B:
                leaves+=1
                fc=ff.flow.tocoo()
                active=fc.data>0
                u,vv,w=fc.row[active],fc.col[active],fc.data[active].astype(np.int64)
                assert (w<=np.asarray(G0[u,vv]).ravel()).all()
                net=np.zeros(node,np.int64)
                np.add.at(net,u,w);np.add.at(net,vv,-w)
                assert net[0]==val and net[1]==-val and not net[2:].any()
                np.savez_compressed(out/f"{p}-{q}-{r}-{e}-{bands}-{path or 'root'}.npz",
                                    u=u,v=vv,w=w,banned=list(ban),n=n,p=p,q=q,r=r,e=e,
                                    bands=bands,flow=val,base=base,reward=outs)
                log.append([path,"cut",upper])
                continue
            # Every outside positive threshold event denotes an actual
            # lower bound on cardinality. A conflict excludes at least
            # one of the two indicated events, even for partial cells.
            occ={}
            for key,A in ids.items():
                if not isp[key]:
                    chosen=np.flatnonzero(reach[A])
                    if len(chosen):
                        occ[key]=int(chosen[-1])
            best=None
            for (i,j),a in occ.items():
                ka,ga=cells[j]
                for jj,(kb,gb) in enumerate(cells):
                    qneed=ranks[j]+ranks[jj]-v+q
                    for h in range(max(1,qneed),max(p,qneed)+1):
                        s=1 if h==qneed else int(cross[p-h+1][levels[i]])+1
                        ii=max(ni if inside[jj] else 0,int(np.searchsorted(levels,s)))
                        bb=occ.get((ii,jj))
                        if bb is None:
                            continue
                        f=partner(v1,v2,ka,ga,kb,gb,h)
                        aa=th[i,j][:a+1]
                        baxis=th[ii,jj][:bb+1]
                        need=np.searchsorted(baxis,f[aa],side="right")
                        kk=np.flatnonzero(need<=bb)
                        if not len(kk):
                            continue
                        cost=np.minimum((aa[-1]-aa[kk]+1)*int(width[i]),
                                        (baxis[-1]-baxis[need[kk]]+1)*int(width[ii]))
                        z=int(kk[int(cost.argmax())]); w=int(need[z])
                        cand=(int(cost.max()),int(ids[i,j][z]),int(ids[ii,jj][w]))
                        if best is None or cand>best:
                            best=cand
            if best is None:
                log.append([path,"open-profile-only",upper])
                continue
            _,u,vv=best
            log.append([path,"incompatible",u,vv])
            stack.append((path+"0",ban+(u,)))
            if u!=vv:
                stack.append((path+"1",ban+(vv,)))
        pending=len(stack)+sum(row[1]=="open-profile-only" for row in log)
        return not pending,dict(e=e,bands=bands,root=root,tree=log,pending=stack,
                                open_count=pending,leaves=leaves)
    logs=[]; closed=[]
    for e in range(t,-1,-1):
        if time.monotonic()>=deadline:
            break
        for bands,num in ((16,5),(48,7),(128,5)):
            if time.monotonic()>=deadline:
                break
            ok,log=branch(e,bands,num,min(deadline,time.monotonic()+max(2,seconds/(t+1))))
            logs.append(log)
            if ok:
                closed.append(e)
                break
    with gzip.open(out/f"tail-{p}-{q}-{r}.json.gz","wt") as f:
        json.dump(dict(split=split,searches=logs,closed=closed),f)
    print("summary",(n,p,q),"among arbitrary q-union projections on",v,
          "tail coordinates, certified maximum-rank offsets",sorted(closed),
          "still open",sorted(set(range(t+1))-set(closed)),
          "split benchmark",B,"elapsed",round(time.monotonic()-start,2),flush=True)

for p,q,r,seconds in [(4,4,4,98),(4,5,3,68),(5,4,5,45),(2,2,4,40),(3,4,3,23)]:
    if time.monotonic()-start>267:
        break
    run(p,q,r,seconds)
```
