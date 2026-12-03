```python
from math import comb
from functools import cache
from pathlib import Path
import tempfile, time, gzip, json, hashlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

clock = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="shifted-trade-radius17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def K(m,t):
    r,e = divmod(m-t,2)
    return (1 << e)*sum(comb(m-e,i) for i in range(r+1))

d=17
N=1<<d
full=N-1
S=np.arange(N,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(N)),np.int16)
F=np.array([pc[S&((1<<j)-1)] for j in range(18)])
peak=(2*F-np.arange(18,dtype=np.int16)[:,None]).max(axis=0)
rc=np.full(N,full,np.int32)
for j in range(d):
    rc^=((S>>j)&1)<<(d-1-j)
add=[S]; strip=[S]
for j in range(d):
    x=full^add[-1]
    add.append(add[-1]|(x&-x))
    strip.append(strip[-1]&(strip[-1]-1))

moves=[]
for row in range(d):
    for i in range(d-1,row-1,-1):
        m=((S>>i)&1).astype(bool)&(F[i]==row)
        if i+1<d:
            m &= ((S>>(i+1))&1)==0
        x=S[m]
        y=x^((1<<i)|((1<<(i+1)) if i+1<d else 0))
        moves.append((x,y))
def zeta(Z):
    for x,y in moves:
        Z[:,x]+=Z[:,y]

def run(p,q,r,seconds):
    start=time.monotonic()
    stop=min(clock+278,start+seconds)
    n=p+q+17
    split=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(split)
    aa=[];ss=[];bb=[]
    for a0 in range(min(p,8)+1):
        for b0 in range(min(q,8-a0)+1):
            s0=S[peak>=np.maximum(2*a0,2*pc+2*b0-17)]
            aa.append(np.full(len(s0),a0,np.int16));bb.append(np.full(len(s0),b0,np.int16))
            ss.append(s0)
    a,s,b=map(np.concatenate,(aa,ss,bb))
    delta=pc[s]-a+b
    W=(np.array([comb(p,j) for j in range(min(p,8)+1)],np.int64)[a]*
       np.array([comb(q,j) for j in range(min(q,8)+1)],np.int64)[b])
    P=(F[2*r,s]>=a+r)&(pc[s]-F[2*r+1,s]+b<=8-r)
    assert int(W[P].sum())==B
    orient=((a,s,delta),(b,rc[s],17-delta))
    def bad(i,ix):
        M=np.zeros(len(ix),np.int16)
        for j in range(1,18):
            M=np.maximum(M,F[j,s[i]]+F[j,s[ix]]-j)
        return M<np.maximum(a[i]+a[ix],pc[s[i]]+pc[s[ix]]+b[i]+b[ix]-17)

    # Count the cost of inserting an entire SHIFTED type, not a single
    # literal set. Exactly one orientation is used for each partner rank;
    # intersection and union losses are never double counted.
    def prices(selected):
        cost=np.zeros(len(s),np.int64)
        for side,(A,T,D) in enumerate(orient):
            for av in np.unique(A[selected]):
                ix=np.flatnonzero(selected&(A==av))
                Z=np.zeros((18,N),np.int64)
                np.add.at(Z,(D[ix],T[ix]),W[ix])
                zeta(Z)
                np.cumsum(Z,axis=0,out=Z)
                for bv in np.unique(A):
                    h=int(av+bv)-1
                    if h<0:
                        continue
                    iy=np.flatnonzero((A==bv)&(D<=17-side))
                    cost[iy]+=Z[17-side-D[iy],add[h][full^T[iy]]]
        return cost
    price=prices(P)
    ip=np.flatnonzero(P)
    assert not price[P].any()
    assert price[~P].min()>0
    rng=np.random.default_rng(413)
    for i in rng.choice(np.flatnonzero(~P),48,replace=False):
        assert price[i]==W[ip[bad(i,ip)]].sum()
    print("case",(n,p,q),"benchmark",B,"types",len(W),"P",len(ip),
          "distinct outside prices",len(np.unique(price[~P])),
          "cheapest shifted price",int(price[~P].min()),flush=True)

    # One dominance DAG per orientation and zero-defect flag. Its paths
    # encode ALL outside -> conflicting-product implications. Preserving
    # all product nodes lets the same DAG serve arbitrary branch filters.
    I=np.flatnonzero(~P)
    Gs=[];Gt=[]
    root=np.full((2,len(I)),-1,np.int32)
    terminals=[]
    node=2
    for side,(A,T,D) in enumerate(orient):
        h=r if not side else 8-r
        tail=full^((1<<(2*h+1))-1)
        for flag in (0,1):
            dom=(F[2*h]>=h+flag)&(pc[S&tail]<=8-h)
            xs=S[dom]
            ids=np.full(N,-1,np.int32)
            ids[xs]=np.arange(node,node+len(xs),dtype=np.int32)
            node+=len(xs)
            for i in range(17):
                z=xs[(xs>>i)==1];y=z^(1<<i)
                ok=dom[y]; Gs.append(ids[z[ok]]);Gt.append(ids[y[ok]])
                if i<16:
                    z=xs[((xs>>i)&3)==1];y=z^(3<<i)
                    ok=dom[y];Gs.append(ids[z[ok]]);Gt.append(ids[y[ok]])
            for av in np.unique(A[I]):
                if int(av==0)!=flag:
                    continue
                ix=np.flatnonzero(A[I]==av)
                up=add[max(0,int(av)-1)][full^T[I[ix]]]
                up^=strip[8-h][up&tail]
                root[side,ix]=ids[up]
            for av in np.unique(A[ip]):
                if av<flag:
                    continue
                ix=np.flatnonzero(A[ip]==av)
                u=ids[strip[int(av)-flag][T[ip[ix]]]]
                assert (u>=0).all()
                terminals.append((u,ix))
    pn=np.arange(node,node+len(ip),dtype=np.int32)
    node+=len(ip)
    for u,j in terminals:
        Gs.append(u);Gt.append(pn[j])
    x,y=np.minimum(*root),np.maximum(*root)
    assert (y>=0).all()
    both=(x>=0)&(x!=y)
    entry=y.copy()
    stride=node
    pairs,inv=np.unique(x[both].astype(np.int64)*stride+y[both],return_inverse=True)
    oi=np.arange(node,node+len(pairs),dtype=np.int32)
    node+=len(pairs)
    entry[both]=oi[inv]
    Gs.extend((oi,oi));Gt.extend(((pairs//stride).astype(np.int32),(pairs%stride).astype(np.int32)))
    gu=np.concatenate(Gs);gv=np.concatenate(Gt)
    del Gs,Gt,terminals
    # No individual implication needs capacity exceeding the full
    # product. Coalesce parallel arcs BEFORE assigning their capacities.
    assert 2*B+2<2**31
    static=csr_matrix((np.ones(len(gu),np.int8),(gu,gv)),shape=(node,node)).astype(np.int64)
    static.data.fill(B+1)
    del gu,gv
    def solve(keep,certificate=None):
        io=np.flatnonzero(keep[I]);jp=np.flatnonzero(keep[ip])
        supply=np.zeros(node,np.int64)
        np.add.at(supply,entry[io],W[I[io]])
        un=np.flatnonzero(supply)
        assert supply.max()<2**31
        G=static+csr_matrix((np.r_[supply[un],W[ip[jp]]],
                        (np.r_[np.zeros(len(un),np.int32),pn[jp]],
                         np.r_[un,np.ones(len(jp),np.int32)])),shape=static.shape)
        ff=maximum_flow(G,0,1)
        R=G-ff.flow; R.eliminate_zeros()
        sc=np.zeros(node,bool)
        sc[breadth_first_order(R,0,return_predecessors=False)]=True
        assert not sc[1]
        flow=int(ff.flow_value)
        base=int(W[ip[jp]].sum());total=int(W[I[io]].sum())
        assert flow==int(G[sc][:,~sc].sum())
        ix=I[io[sc[entry[io]]]]
        fam=np.r_[ix,ip[jp[~sc[pn[jp]]]]]
        ub=base+total-flow
        assert int(W[fam].sum())==ub
        if certificate:
            fc=ff.flow.tocoo()
            e=fc.data>0
            u,v,z=fc.row[e],fc.col[e],fc.data[e].astype(np.int64)
            assert (z<=np.asarray(G[u,v]).ravel()).all()
            bal=np.zeros(node,np.int64)
            np.add.at(bal,u,z);np.add.at(bal,v,-z)
            assert bal[0]==flow and bal[1]==-flow and not bal[2:].any()
            np.savez_compressed(out/certificate,u=u,v=v,w=z,source=np.packbits(sc),
                                allowed=np.packbits(keep),flow=flow,base=base,total=total)
        return ub,ix,fam

    # A sequence of ALL left shifts can only increase overlap with this
    # fixed shifted product. Type saturation cannot increase its deletion
    # count either. Thus any deletion-radius exclusion below applies even
    # to nonshifted, non-orbit-complete original families.
    vals=np.unique(price[I])
    lo=-1;hi=len(vals)
    while hi-lo>1:
        mid=(lo+hi)//2
        ub,_,_=solve(price<=vals[mid])
        if ub>B: hi=mid
        else: lo=mid
    good=0 if lo<0 else int(vals[lo])
    ub,_,_=solve(price<=good,f"p{p}q{q}-zero.npz")
    assert ub==B
    if hi==len(vals):
        print("UNRESTRICTED optimum",B,flush=True)
        return
    first=int(vals[hi])
    ub,ix,_=solve(price<=first)
    print("shifted all-supplier closure: last zero / first positive price",good,first,
          "outside types and total weight at last zero",int(np.sum((price<=good)&~P)),
          int(W[(price<=good)&~P].sum()),"first relaxed gain",ub-B,flush=True)

    # Use a pair of completely incompatible sectors to branch. Their
    # union need not be a partition: a clique may avoid BOTH.
    def sector(side,c,mask,idx):
        A,T,_=orient[side]
        use=np.ones(len(idx),bool)
        for j in range(18):
            use &= F[j,T[idx]]-A[idx] <= int(F[j,mask])+c
        return use
    def splitter(ix):
        if not len(ix):
            return None
        sel=np.unique(np.r_[np.argsort(-W[ix])[:10],
                   np.linspace(0,len(ix)-1,min(len(ix),16),dtype=int),
                   rng.choice(len(ix),min(20,len(ix)),replace=False)])
        best=None
        for i in ix[sel]:
            for side,(A,T,_) in enumerate(orient):
                c=-int(A[i]);mask=int(T[i])
                y=sector(side,-1-c,full^mask,ix)
                if not y.any():
                    continue
                x=sector(side,c,mask,ix)
                assert not (x&y).any() and x.any()
                v1=int(W[ix[x]].sum());v2=int(W[ix[y]].sum())
                key=(min(v1,v2),v1*v2,side,c,mask)
                if best is None or key>best: best=key
        if best is not None:
            return best[-3:]
        # Samples never justify declaring compatibility. Check all remaining
        # outsider types if the sampled pivots did not exhibit a conflict.
        for i in ix:
            loc=ix[bad(i,ix)]
            if len(loc):
                for side,(A,T,_) in enumerate(orient):
                    c=-int(A[i]);mask=int(T[i])
                    if sector(side,-1-c,full^mask,loc[:1])[0]:
                        return side,c,mask
                raise AssertionError("unaccounted prefix conflict")
        return None

    history=[]
    current=hi
    while current<len(vals) and time.monotonic()<stop-3:
        c=int(vals[current])
        keep=price<=c
        stack=[("",keep)]
        initial_count=len(history)
        unresolved=False
        while stack and len(history)-initial_count<55 and time.monotonic()<stop-2:
            path,ok=stack.pop()
            ub,ix,fam=solve(ok)
            if ub<=B:
                label=f"p{p}q{q}-c{c}-{path or 'root'}.npz"
                ub1,_,_=solve(ok,label)
                assert ub1==ub
                history.append([c,path,"cut",ub,label]);continue
            rule=splitter(ix)
            if rule is None:
                # Replay every self-pair and unordered pair directly
                # with the minimum literal intersection/omission sizes.
                for j,i in enumerate(fam):
                    jj=fam[j:]
                    ones=np.maximum(0,p-a[i]-a[jj])+pc[s[i]&s[jj]]+np.maximum(0,b[i]+b[jj]-q)
                    zeros=np.maximum(0,a[i]+a[jj]-p)+pc[full^(s[i]|s[jj])]+np.maximum(0,q-b[i]-b[jj])
                    assert (ones>=p).all() and (zeros>=q).all()
                wt=sum(comb(p,int(a[i]))*comb(q,int(b[i])) for i in fam)
                assert wt==ub>max(K(j,p)*K(n-j,q) for j in range(p,n-q+1))
                witness=[(int(a[i]),int(s[i]),int(b[i])) for i in fam]
                print("VERIFIED WIN",n,p,q,"(head holes,17-bit middle mask,tail hits)",
                      witness,wt,split,flush=True)
                return
            side,c0,mask=rule
            ai=np.flatnonzero(ok)
            ch0=ok.copy();ch1=ok.copy()
            ch0[ai[sector(side,c0,mask,ai)]]=False
            ch1[ai[sector(side,-1-c0,full^mask,ai)]]=False
            history.append([c,path,"split",side,c0,mask,ub])
            stack.extend([(path+"1",ch1),(path+"0",ch0)])
        if stack:
            history.append([c,"pending",[path for path,ok in stack]])
            break
        current+=1
    necessary=int(vals[current]) if current<len(vals) else None
    obj=dict(n=n,p=p,q=q,r=r,benchmarks=split,first_relaxed_price=first,
             zero_price=good,first_unexcluded_shifted_price=necessary,tree=history)
    raw=json.dumps(obj,separators=(",",":")).encode()
    (out/f"tree-{p}-{q}.json.gz").write_bytes(gzip.compress(raw,mtime=0))
    print("completed positive-price levels",current-hi,"decision entries",len(history),
          "minimum material product deletions required for ANY strict winner",necessary,
          "tree SHA256",hashlib.sha256(raw).hexdigest(),
          "elapsed",round(time.monotonic()-clock,2),flush=True)

for args in [(4,4,4,126),(8,10,3,58),(4,5,3,45),(2,2,4,36)]:
    if time.monotonic()-clock>257:
        break
    run(*args)
```
