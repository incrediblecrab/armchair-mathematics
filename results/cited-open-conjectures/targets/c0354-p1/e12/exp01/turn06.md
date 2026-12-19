```python
from math import comb
from functools import lru_cache
from collections import Counter
from pathlib import Path
import tempfile, time, gzip, json, hashlib, base64
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra, maximum_flow

out = Path(tempfile.mkdtemp(prefix="trade-oddwalk17-", dir="."))
start = time.monotonic()
print("certificate directory:", out.resolve(), flush=True)

def K(m,t):
    r,e = divmod(m-t,2)
    return (1 << e)*sum(comb(m-e,i) for i in range(r+1))

# A cycle with k product members and k+1 outsiders charges k deletions,
# even when there is no triangle. Use literal conflicting sets, not just a
# cycle of orbit labels. Averaging the literal cycle over block permutations
# gives a valid cut for partial orbits. This never requires the family
# being tested to have a symmetry.
def search(p,q,r,seconds):
    deadline = min(start+278,time.monotonic()+seconds)
    n = p+q+17
    m,v = p+2*r-2,q+2*(8-r)-2
    assert 0<r<8 and n==m+5+v
    benchmark = [K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B = max(benchmark)
    X,W,P = [],[],[]
    for k in range(m+1):
        for t in range(32):
            for h in range(v+1):
                def inside(b):
                    cut=2*(b-r+1)
                    return (k+(t&((1<<cut)-1)).bit_count()>=p+b and
                            h+(t>>(cut+1)).bit_count()<=8-b)
                if any(inside(b) for b in (r-1,r,r+1)):
                    X.append((k,t,h))
                    W.append(comb(m,k)*comb(v,h))
                    P.append(inside(r))
    P=np.array(P,bool)
    W=np.array(W,np.int64)
    X=np.array(X,np.int16)
    assert int(W[P].sum())==B
    N=len(X)
    k,t,h=X.T
    pc=np.array([i.bit_count() for i in range(32)],np.int16)
    rank=k+pc[t]+h
    lim=(np.maximum(p,rank[:,None]+rank-n+q)-1-pc[t[:,None]&t])
    con=(np.maximum(0,k[:,None]+k-m)+np.maximum(0,h[:,None]+h-v)<=lim)
    assert not con.diagonal().any() and not con[np.ix_(P,P)].any()
    ou,pr=np.nonzero(con & (~P)[:,None] & P[None,:])
    s0,s1=N,N+1
    inf=int(W.sum())+1
    assert inf<2**31
    G=csr_matrix((np.r_[W[~P],W[P],np.full(len(ou),inf)],
                  (np.r_[np.full((~P).sum(),s0),np.flatnonzero(P),ou],
                   np.r_[np.flatnonzero(~P),np.full(P.sum(),s1),pr])),
                 shape=(N+2,N+2))
    ff=maximum_flow(G,s0,s1)
    root=int(W[~P].sum())-int(ff.flow_value)
    print("case",(n,p,q),"benchmark",B,"closure gain before outside conflicts",root,flush=True)

    def isbad(x,y):
        return (x&y).bit_count()<p or (x|y).bit_count()>n-q

    def cell(x):
        return ((x&((1<<m)-1)).bit_count(),(x>>m)&31,(x>>(m+5)).bit_count())

    def first(z,j):
        a=0
        for _ in range(j):
            b=z&-z
            assert b
            a|=b
            z-=b
        return a

    # Vertices of this auxiliary graph are cells further split by their
    # intersection counts with ONE fixed source set in each large block.
    # An alternating walk in the quotient lifts from that source by taking
    # the least possible overlap with the preceding set, separately in
    # each of the four subblocks. Checking the closing edge is then exact.
    @lru_cache(maxsize=12)
    def anchored(K0,H0):
        dims=np.array((K0,m-K0,H0,v-H0),np.int16)
        cellid=[]
        states=[]
        slices=[]
        for i,(ki,ti,hi) in enumerate(X.tolist()):
            begin=len(states)
            for a in range(max(0,ki-m+K0),min(K0,ki)+1):
                for b in range(max(0,hi-v+H0),min(H0,hi)+1):
                    states.append((a,ki-a,b,hi-b))
                    cellid.append(i)
            slices.append(np.arange(begin,len(states),dtype=np.int32))
        st=np.array(states,np.int16)
        ci=np.array(cellid,np.int32)
        us,vs=[],[]
        for i in np.flatnonzero(~P):
            jj=np.flatnonzero(con[i]&P)
            if not len(jj):
                continue
            y=np.concatenate([slices[j] for j in jj])
            x=slices[i]
            overlap=np.maximum(0,st[x,None,:]+st[y][None,:,:]-dims).sum(axis=2)
            a,b=np.nonzero(overlap<=lim[i,ci[y]])
            if len(a):
                us.append(x[a]); vs.append(y[b])
        u=np.concatenate(us); w=np.concatenate(vs)
        graph=csr_matrix((np.ones(2*len(u),np.int8),
                          (np.r_[u,w],np.r_[w,u])),shape=(len(st),len(st)))
        row=np.repeat(np.arange(len(st),dtype=np.int32),np.diff(graph.indptr))
        return st,ci,slices,graph,ci[row],ci[graph.indices]

    def lift(path,st,ci,K0,H0):
        dims=(K0,m-K0,H0,v-H0)
        offsets=(0,K0,m+5,m+5+H0)
        masks=[((1<<d)-1)<<a for d,a in zip(dims,offsets)]
        walk=[]
        last=0
        for u in path:
            i=int(ci[u])
            y=int(t[i])<<m
            for mask,ct in zip(masks,st[u]):
                cnt=int(ct)
                good=mask&~last
                j=min(cnt,good.bit_count())
                y|=first(good,j)|first(mask&last,cnt-j)
            assert cell(y)==tuple(X[i])
            if walk:
                assert isbad(last,y)
            walk.append(y)
            last=y
        assert isbad(walk[-1],walk[0]) and len(walk)%2==1
        return walk

    # Normalized occupancies x_i are fractions of *actual* cells occupied.
    # Every row is either a conflicting pair or an odd literal closed walk.
    # An exact rational dual, not the floating-point objective, certifies
    # every bound reported below.
    eu,ev=np.nonzero(np.triu(con,1))
    rows=[(int(i),int(j)) for i,j in zip(eu,ev)]
    witnesses={}
    seen=set(rows)
    def endpoint(i):
        ki,ti,hi=map(int,X[i])
        return ((1<<ki)-1)|(ti<<m)|(((1<<hi)-1)<<(m+5))
    def edge_literal(i,j):
        kj,tj,hj=map(int,X[j])
        y=(((1<<kj)-1)<<(m-kj))|(tj<<m)|(((1<<hj)-1)<<(m+5+v-hj))
        return [endpoint(i),y]

    bestroof=None
    it=0
    while time.monotonic()<deadline:
        widths=np.array([len(row) for row in rows],np.int32)
        z=np.fromiter((i for row in rows for i in row),np.int32,int(widths.sum()))
        ptr=np.r_[0,np.cumsum(widths)]
        A=csr_matrix((np.ones(len(z)),z,ptr),shape=(len(rows),N))
        A.sum_duplicates()
        rhs=widths//2
        res=linprog(-W.astype(float),A_ub=A,b_ub=rhs,bounds=(0,1),method="highs")
        assert res.success,res.message
        scale=1<<34
        rem=[int(w)*scale for w in W]
        roof=0
        cert=[]
        for u in np.flatnonzero(res.ineqlin.marginals < -1e-10):
            y=round(-float(res.ineqlin.marginals[u])*scale)
            if not y:
                continue
            row=rows[u]
            walk=witnesses[u] if u in witnesses else edge_literal(*row)
            assert sorted(cell(a) for a in walk)==sorted(tuple(X[i]) for i in row)
            assert all(isbad(a,b) for a,b in zip(walk,walk[1:]+walk[:1]))
            for i in row:
                rem[i]-=y
            roof+=y*(len(row)//2)
            cert.append([y,walk])
        roof+=sum(max(0,c) for c in rem)
        upper=roof//scale
        if bestroof is None or roof<bestroof:
            bestroof=roof
            obj=dict(n=n,p=p,q=q,r=r,blocks=[m,5,v],benchmark_by_m=benchmark,
                     scale=scale,dual=cert,upper_numerator=roof,
                     domain="union of canonical products of radii r-1,r,r+1")
            raw=json.dumps(obj,separators=(",",":")).encode()
            packed=gzip.compress(raw,mtime=0)
            (out/f"{p}-{q}.json.gz").write_bytes(packed)
        if it<4 or it%10==0 or upper<=B:
            print("round",it,"valid rows",len(rows),"certified gain bound",upper-B,
                  "dual terms",len(cert),flush=True)
        if upper<=B:
            print("ALL partial-orbit trades within the three suppliers closed",
                  (n,p,q),"best count",B,"certificate bytes",len(packed),
                  "sha256",hashlib.sha256(raw).hexdigest(),
                  "used row lengths",dict(Counter(len(w) for _,w in cert)),flush=True)
            if (p,q)==(4,4) and len(packed)<7500:
                print("portable priority certificate (base85 of gzip JSON)",
                      base64.b85encode(packed).decode(),flush=True)
            break

        x=np.clip(res.x,0,1)
        frac=(x>1e-8)&(x<1-1e-8)
        oi=np.flatnonzero(~P&frac)
        groups={}
        for i in oi:
            if (con[i]&~P&frac).any():
                groups.setdefault((int(k[i]),int(h[i])),[]).append(int(i))
        # Expensive separation is only run on fractional outsiders. An
        # integral vertex on a closed odd walk forces total edge slack >=1.
        gs=sorted(groups,key=lambda g:-sum(int(W[i]) for i in groups[g]))
        new={}
        exhausted=True
        for K0,H0 in gs:
            if time.monotonic()>=deadline:
                exhausted=False
                break
            st,ci,ss,graph,cu,cv=anchored(K0,H0)
            cost=np.maximum(0,1-x[cu]-x[cv])
            Hgraph=csr_matrix((cost,graph.indices,graph.indptr),shape=graph.shape)
            ids=groups[K0,H0]
            orig=np.array([ss[i][np.flatnonzero((st[ss[i],0]==K0)&
                                              (st[ss[i],2]==H0))[0]] for i in ids])
            dist,pre=dijkstra(Hgraph,directed=True,indices=orig,limit=1.000001,
                              return_predecessors=True)
            for ii,i in enumerate(ids):
                for j in np.flatnonzero(con[i]&~P&frac):
                    targets=ss[j]
                    targets=targets[st[targets,0]+st[targets,2]<=lim[i,j]]
                    if not len(targets):
                        continue
                    u=int(targets[np.argmin(dist[ii,targets])])
                    loss=dist[ii,u]+max(0.,1-x[i]-x[j])
                    if loss>=1-1e-7:
                        continue
                    path=[u]
                    while u!=orig[ii]:
                        u=int(pre[ii,u])
                        assert u>=0 and len(path)<=len(st)
                        path.append(u)
                    path.reverse()
                    key=tuple(sorted(map(int,ci[path])))
                    if key in seen or key in new:
                        continue
                    assert len(key)%2==1 and x[list(key)].sum()>len(key)//2+1e-8
                    new[key]=lift(path,st,ci,K0,H0)
            if len(new)>=3000:
                exhausted=False
                break
        if not new:
            print("no further violated one-outside-edge walks found; separator exhausted:",
                  exhausted,"remaining certified gap",bestroof//scale-B,flush=True)
            break
        for key,walk in new.items():
            seen.add(key)
            witnesses[len(rows)]=walk
            rows.append(key)
        if it<4:
            print("added actual odd walks by length",dict(Counter(map(len,new))),flush=True)
        it+=1
    print("end case",(n,p,q),"rounds",it,"best certified gain upper bound",
          None if bestroof is None else bestroof//(1<<34)-B,flush=True)
    anchored.cache_clear()

search(4,4,4,150)
for p,q,r,secs in [(4,5,3,44),(2,2,4,40),(3,4,3,28),(8,10,3,20)]:
    if time.monotonic()-start<270:
        search(p,q,r,secs)
```
