```python
from math import comb
from functools import cache
from pathlib import Path
import tempfile, time, json, gzip, hashlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

clock = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-joint-budget17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def K(n,t):
    r,e = divmod(n-t,2)
    return (1 << e)*sum(comb(n-e,i) for i in range(r+1))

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
        moves.append((x,x^((1<<i)|((1<<(i+1)) if i+1<d else 0))))

def run(p,q,r,previous,seconds):
    deadline=min(clock+277,time.monotonic()+seconds)
    n=p+q+17
    split=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(split)
    aa=[];ss=[];bb=[]
    for a0 in range(min(p,8)+1):
        for b0 in range(min(q,8-a0)+1):
            t=S[peak>=np.maximum(2*a0,2*pc+2*b0-17)]
            aa.append(np.full(len(t),a0,np.int16));bb.append(np.full(len(t),b0,np.int16))
            ss.append(t)
    a,s,b=map(np.concatenate,(aa,ss,bb))
    delta=pc[s]-a+b
    W=(np.array([comb(p,j) for j in range(min(p,8)+1)],np.int64)[a]*
       np.array([comb(q,j) for j in range(min(q,8)+1)],np.int64)[b])
    P=(F[2*r,s]>=a+r)&(pc[s]-F[2*r+1,s]+b<=8-r)
    ip=np.flatnonzero(P); io=np.flatnonzero(~P)
    assert int(W[ip].sum())==B
    orient=((a,s,delta),(b,rc[s],17-delta))
    def bad(i,ix):
        M=np.zeros(len(ix),np.int16)
        for j in range(1,18):
            M=np.maximum(M,F[j,s[i]]+F[j,s[ix]]-j)
        return M<np.maximum(a[i]+a[ix],pc[s[i]]+pc[s[ix]]+b[i]+b[ix]-17)
    def prices(jp):
        ans=np.zeros(len(io),np.int64)
        for side,(A,T,D) in enumerate(orient):
            for av in np.unique(A[jp]):
                ids=jp[A[jp]==av]
                Z=np.zeros((18,N),np.int64)
                np.add.at(Z,(D[ids],T[ids]),W[ids])
                for x,y in moves:
                    Z[:,x]+=Z[:,y]
                np.cumsum(Z,axis=0,out=Z)
                for bv in np.unique(A[io]):
                    h=int(av+bv)-1
                    if h>=0:
                        ix=np.flatnonzero((A[io]==bv)&(D[io]<=17-side))
                        t=io[ix]
                        ans[ix]+=Z[17-side-D[t],add[h][full^T[t]]]
        return ans

    # Partition the actual product, not the outsiders. A deletion can be
    # counted once in each partition, but never twice within a partition.
    low=delta[ip]<=8
    L=prices(ip[low]); R=prices(ip[~low]); cost=L+R
    rng=np.random.default_rng(20261203)
    for i in rng.choice(len(io),24,replace=False):
        z=bad(io[i],ip)
        assert L[i]==int(W[ip[z&low]].sum()) and R[i]==int(W[ip[z&~low]].sum())
    assert int(cost.min())>0
    print("case",(n,p,q),"benchmark",B,"product partition weights",
          int(W[ip[low]].sum()),int(W[ip[~low]].sum()),flush=True)

    # Reachability encodes the two exact outside-to-product obligations.
    root=np.full((2,len(io)),-1,np.int32)
    gu=[];gv=[];ends=[];node=2
    for side,(A,T,D) in enumerate(orient):
        h=r if side==0 else 8-r
        tail=full^((1<<(2*h+1))-1)
        for flag in (0,1):
            ok=(F[2*h]>=h+flag)&(pc[S&tail]<=8-h)
            xs=S[ok]
            ids=np.full(N,-1,np.int32)
            ids[xs]=np.arange(node,node+len(xs),dtype=np.int32)
            node+=len(xs)
            for i in range(d):
                z=xs[(xs>>i)==1];y=z^(1<<i);keep=ok[y]
                gu.append(ids[z[keep]]);gv.append(ids[y[keep]])
                if i+1<d:
                    z=xs[((xs>>i)&3)==1];y=z^(3<<i);keep=ok[y]
                    gu.append(ids[z[keep]]);gv.append(ids[y[keep]])
            for av in np.unique(A[io]):
                if int(av==0)!=flag:
                    continue
                ix=np.flatnonzero(A[io]==av)
                up=add[max(0,int(av)-1)][full^T[io[ix]]]
                up^=strip[8-h][up&tail]
                root[side,ix]=ids[up]
            for av in np.unique(A[ip]):
                if av<flag:
                    continue
                ix=np.flatnonzero(A[ip]==av)
                u=ids[strip[int(av)-flag][T[ip[ix]]]]
                assert (u>=0).all()
                ends.append((u,ix))
    pn=np.arange(node,node+len(ip),dtype=np.int32)
    node+=len(ip)
    for u,j in ends:
        gu.append(u);gv.append(pn[j])
    x,y=np.minimum(*root),np.maximum(*root)
    assert (y>=0).all()
    both=(x>=0)&(x!=y)
    entry=y.copy()
    stride=node
    pairs,inv=np.unique(x[both].astype(np.int64)*stride+y[both],return_inverse=True)
    oi=np.arange(node,node+len(pairs),dtype=np.int32);node+=len(pairs)
    entry[both]=oi[inv]
    gu.extend((oi,oi,pn))
    gv.extend(((pairs//stride).astype(np.int32),(pairs%stride).astype(np.int32),
               np.ones(len(ip),np.int32)))
    assert 2*B+2<2**31
    G=csr_matrix((np.ones(sum(map(len,gu)),np.int32),(np.concatenate(gu),np.concatenate(gv))),
                 shape=(node,node))
    G.data.fill(B+1)
    # Product nodes have exactly one outgoing arc in G, to the sink.
    assert (G.indptr[pn+1]-G.indptr[pn]==1).all()
    assert (G.indices[G.indptr[pn]]==1).all()
    G.data[G.indptr[pn]]=W[ip]
    del gu,gv,ends

    nflow=0
    def solve(allowed):
        nonlocal nflow
        supply=np.zeros(node,np.int64)
        ix=np.flatnonzero(allowed)
        np.add.at(supply,entry[ix],W[io[ix]])
        un=np.flatnonzero(supply)
        assert supply.max()<2**31
        if not len(un):
            return 0,np.empty(0,np.int32),None
        G0=G+csr_matrix((supply[un].astype(np.int32),(np.zeros(len(un),np.int32),un)),
                       shape=G.shape)
        ff=maximum_flow(G0,0,1)
        nflow+=1
        val=int(ff.flow_value)
        gain=int(supply.sum())-val
        assert gain>=0
        if not gain:
            # Positive arcs alone prove that every outsider can be paid.
            ff0=ff.flow.tocoo()
            pos=ff0.data>0
            u,v,z=ff0.row[pos],ff0.col[pos],ff0.data[pos]
            assert (z<=np.asarray(G0[u,v]).ravel()).all()
            bal=np.zeros(node,np.int64)
            np.add.at(bal,u,z);np.add.at(bal,v,-z)
            assert bal[0]==val and bal[1]==-val and not bal[2:].any()
            return gain,np.empty(0,np.int32),(u,v,z,val)
        res=G0-ff.flow;res.eliminate_zeros()
        reach=np.zeros(node,bool)
        reach[breadth_first_order(res,0,return_predecessors=False)]=True
        assert not reach[1] and int(G0[reach][:,~reach].sum())==val
        return gain,ix[reach[entry[ix]]],None

    def sector(side,c,mask,idx):
        A,T,_=orient[side]
        use=np.ones(len(idx),bool)
        for j in range(18):
            use &= F[j,T[idx]]-A[idx] <= int(F[j,mask])+c
        return use

    # Besides the fixed rank partition, allow the conflict set of ONE
    # optimizer outsider to partition P. Its share and its complement's
    # share of the same total deletion budget have to fit simultaneously.
    parts=[("rank<=8",L,R,int(W[ip[low]].sum()),int(W[ip[~low]].sum()))]
    def add_part(index):
        title="D:"+str(int(io[index]))
        for z,part in enumerate(parts):
            if part[0]==title:
                return z
        if len(parts)>=4 or time.monotonic()>deadline-10:
            return None
        sel=ip[bad(int(io[index]),ip)]
        half=prices(sel)
        assert (half<=cost).all() and int(half[index])==int(cost[index])
        sz=int(W[sel].sum())
        parts.append((title,half,cost-half,sz,B-sz))
        return len(parts)-1

    # Each node represents ALL trades whose TOTAL deletion count is at
    # most Cbud. If the count lost in a part is z, splitting at t covers
    # the disjoint possibilities z<=t and z>=t+1. In the latter branch
    # no individual outsider can cost more than Cbud-t-1 in the complement.
    # A branch on incompatible sectors likewise imposes no trade-size cap.
    def certify(Cbud,maxnodes):
        leaves=[];rules=[];generated=0
        cand=cost<=Cbud
        lim=min(Cbud,parts[0][3])
        # Under reverse-complement at the central diagonal split we may
        # put the smaller of the two rank losses on the low-rank side.
        if p==q and r==4:
            lim=min(lim,Cbud//2)
        cand &= L<=lim
        stack=[("",cand,{0:(0,lim)})]
        while stack and generated<maxnodes and time.monotonic()<deadline-2:
            path,ok,windows=stack.pop()
            gain,chosen,cert=solve(ok)
            generated+=1
            if not gain:
                if cert is not None:
                    u,v,z,val=cert
                    # Keep flow files for COMPLETE and incomplete attempts;
                    # never count an incomplete tree as proving a radius.
                    label=f"{p}-{q}-{Cbud}-{path or 'root'}.npz"
                    np.savez_compressed(out/label,u=u,v=v,w=z)
                else:
                    label=None;val=0
                leaves.append([path,int(ok.sum()),int(val),label])
                continue
            if generated<=2:
                print("trial budget",Cbud,"node",path or "root",
                      "positive relaxed gain",gain,"optimizer types",len(chosen),flush=True)

            # Pick the budget split that removes the most optimizer
            # weight on its WORSE side. Quantiles are for branching
            # only: every pruning inequality uses exact integer prices.
            def choose_budget():
                best=None
                for h,(_,lft,rgt,sz,szc) in enumerate(parts):
                    lo,hi=windows.get(h,(0,min(sz,Cbud)))
                    if lo>=hi:
                        continue
                    v1=lft[chosen]; v2=Cbud-rgt[chosen]
                    top=min(hi-1,int(v1.max())-1)
                    bot=max(lo,int(v2.min()))
                    if bot>top:
                        continue
                    for t0 in np.linspace(bot,top,13,dtype=np.int64):
                        cut=int(t0)
                        a0=int(W[io[chosen[v1>cut]]].sum())
                        a1=int(W[io[chosen[v2<=cut]]].sum())
                        key=(min(a0,a1),a0*a1,h,cut)
                        if best is None or key>best:
                            best=key
                return best
            dec=choose_budget()
            # If ranks alone cannot split this optimizer efficiently,
            # obtain an adaptive literal deletion partition. Choose a
            # high-priced outsider; it owes ALL its price in that part.
            if (dec is None or dec[0]<2*gain) and len(parts)<4 and len(chosen):
                candidates=chosen[np.argsort(-cost[chosen])[:8]]
                for i0 in candidates:
                    if f"D:{int(io[i0])}" not in [v[0] for v in parts]:
                        if add_part(int(i0)) is not None:
                            dec=choose_budget()
                        break
            if dec is not None and dec[0]>0:
                _,__,h,cut=dec
                _,left,right,sz,szc=parts[h]
                lo,hi=windows.get(h,(0,min(sz,Cbud)))
                w0=dict(windows);w0[h]=(lo,cut)
                w1=dict(windows);w1[h]=(cut+1,hi)
                rules.append([path,"budget",h,cut,gain])
                stack.append((path+"1",ok&(right<=Cbud-cut-1),w1))
                stack.append((path+"0",ok&(left<=cut),w0))
                continue

            # Only OUTSIDE types are pruned on these branches. Every
            # product vertex remains available; this is a relaxation.
            choices=chosen[np.linspace(0,len(chosen)-1,min(35,len(chosen)),dtype=int)]
            ix=io[chosen];best=None
            for i0 in choices:
                material=io[i0]
                for side,(A,T,_) in enumerate(orient):
                    c=-int(A[material]);m=int(T[material])
                    sy=sector(side,-1-c,full^m,ix)
                    if sy.any():
                        sx=sector(side,c,m,ix)
                        w0=int(W[ix[sx]].sum());w1=int(W[ix[sy]].sum())
                        z=(min(w0,w1),w0*w1,side,c,m)
                        if best is None or z>best:
                            best=z
            if best is None:
                # An unresolved relaxation is never a counterexample.
                stack.append((path,ok,windows))
                break
            _,__,side,c,m=best
            here=np.flatnonzero(ok)
            ch0=ok.copy();ch1=ok.copy()
            ch0[here[sector(side,c,m,io[here])]]=False
            ch1[here[sector(side,-1-c,full^m,io[here])]]=False
            rules.append([path,"incompat",side,c,m,gain])
            stack.extend([(path+"1",ch1,windows),(path+"0",ch0,windows)])

        obj=dict(p=p,q=q,r=r,benchmarks=split,budget=Cbud,
                 part_names=[v[0] for v in parts],initial_left_limit=lim,
                 leaves=leaves,rules=rules,open=[x[0] for x in stack])
        raw=json.dumps(obj,separators=(",",":")).encode()
        (out/f"tree-{p}-{q}-{Cbud}.json.gz").write_bytes(gzip.compress(raw,mtime=0))
        print("budget decision",(p,q),Cbud,"audited leaves",len(leaves),
              "branches",len(rules),"open",len(stack),"tree SHA256",
              hashlib.sha256(raw).hexdigest(),flush=True)
        if not stack and len(rules)<=20:
            print("portable replay: budget, part names, split rules, leaf path/flow",
                  Cbud,obj["part_names"],[z[:-1] for z in rules],
                  [(x[0],x[2]) for x in leaves],flush=True)
        return not stack

    # Try jumps rather than re-proving every successive price level.
    # The reported lower bound is based ONLY on fully covered budgets.
    vals=np.unique(cost)
    best=None
    for frac,maxnodes in [(0.01,15),(0.06,22),(0.15,31),(0.28,27)]:
        if time.monotonic()>deadline-3:
            break
        budget=min(B-1,previous+int(frac*B))
        if certify(budget,maxnodes):
            best=budget
        else:
            lo=previous-1 if best is None else best
            if time.monotonic()<deadline-8 and budget-lo>100:
                mid=(lo+budget)//2
                if certify(mid,13):
                    best=mid
            break
    print("joint-deletion result",(n,p,q),"largest newly certified budget",best,
          "necessary material deletions",best+1 if best is not None else previous,
          "flow computations",nflow,"elapsed",round(time.monotonic()-clock,2),flush=True)

for args in [(4,4,4,301011,143),(8,10,3,8281872,69),(4,5,3,458376,56)]:
    if time.monotonic()-clock>265:
        break
    run(*args)
```
