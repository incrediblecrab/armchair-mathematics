```python
from math import comb
from functools import cache
from collections import Counter, defaultdict
from pathlib import Path
import base64, tempfile, time, zlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

J=np.arange(14,dtype=np.int16)
P=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)]
            for s in range(8192)],dtype=np.int16)
size=P[:,-1]; peak=(2*P-J).max(axis=1)
types=[(a,int(s),b) for a in range(6) for b in range(6-a)
       for s in np.flatnonzero(peak>=np.maximum(2*a,2*size+2*b-13))]
A,S,D=np.array(types,dtype=np.int32).T
N=len(types); assert N==28382
K=size[S]; h=K+D-A
F=(P[S].T-A).astype(np.int16)
Y=(F-h).astype(np.int16)
products=np.stack([(A+2*r-P[S,2*r]<=r)&(D+K-P[S,2*r+1]<=6-r)
                   for r in range(7)])
assert products.any(axis=0).all()

# Exact weighted coloring certificate: a bin (multiplicity, vertex tuple)
# covers every vertex in the tuple that many times. Its vertices must
# pairwise FAIL the prefix test, so any clique takes at most its cost.
# Start with one product clique, then insert the uncovered part of each
# further product. Max flow packs the new vertices into old bins. Bins
# can split integrally; no rounding or fractional graph assumption.
def anchor(key):
    if key is None: return np.ones(N,dtype=bool)
    u,v,j,l=key
    return ((A<=u)&(D<=v)&(K>=A+u)&(K<=13-D-v)&
            ((A<u)|(K>=j))&((D<v)|(K<=l))&
            (P[S,j]>=A+u)&(13-j-K+P[S,j]>=D)&
            (P[S,l]>=A)&(13-l-K+P[S,l]>=D+v))

def insert(bins, batch, W, salt):
    if not len(batch): return bins,(0,0,0)
    if not bins: return [(int(W[x]),(int(x),)) for x in batch],(0,0,0)
    X=F[:,batch]; Z=Y[:,batch]
    hot=[{c:bits(row>=c) for c in range(-32,33)} for row in X]
    cold=[{c:bits(row>=c) for c in range(-32,33)} for row in Z]
    full=(1<<len(batch))-1
    @cache
    def allowed(v):
        good=0
        for j in range(14):
            good |= hot[j][j-int(F[j,v])] & cold[j][j-13-int(Y[j,v])]
        return full^good

    pool=defaultdict(list); result=[]
    for mult,cl in bins:
        m=full
        for v in cl:
            m &= allowed(v)
            if not m: break
        if m: pool[m].append([mult,cl])
        else: result.append((mult,cl))
    if not pool:
        return bins+[(int(W[x]),(int(x),)) for x in batch],(0,0,0)
    masks=sorted(pool)
    left=[pool[m] for m in masks]
    supply=np.array([sum(c for c,_ in g) for g in left],dtype=np.int64)
    nl=len(left); nbytes=(len(batch)+7)//8
    # Quotient both sides by their exact compatibility signatures.
    # This preserves every edge capacity and enables expansion of flow
    # arcs back to actual type tuples, including every individual bin.
    packed=np.frombuffer(b"".join(m.to_bytes(nbytes,"little") for m in masks),
                         dtype=np.uint8).reshape(nl,nbytes)
    colgroups=defaultdict(list)
    for begin in range(0,nbytes,64):
        block=np.unpackbits(packed[:,begin:begin+64],axis=1,bitorder="little")
        sig=np.packbits(block.T,axis=1,bitorder="little")
        for i,row in enumerate(sig):
            k=8*begin+i
            if k==len(batch): break
            colgroups[row.tobytes()].append(int(batch[k]))
    sigs=sorted(colgroups)
    right=[colgroups[s] for s in sigs]
    nr=len(right)
    demand=np.array([sum(int(W[x]) for x in g) for g in right],dtype=np.int64)
    src=nl+nr; sink=src+1
    xx=[np.full(nl,src,dtype=np.int32),nl+np.arange(nr,dtype=np.int32)]
    yy=[np.arange(nl,dtype=np.int32),np.full(nr,sink,dtype=np.int32)]
    cc=[supply,demand]
    # Finite arc capacities suffice: at most min(supply,demand) on an arc.
    for j,s in enumerate(sigs):
        ii=np.flatnonzero(np.unpackbits(np.frombuffer(s,dtype=np.uint8),
                                       bitorder="little")[:nl])
        if ii.size:
            xx.append(ii); yy.append(np.full(len(ii),nl+j,dtype=np.int32))
            cc.append(np.minimum(supply[ii],demand[j]))
    assert max(int(supply.max()),int(demand.max()))<2**31
    net=coo_matrix((np.concatenate(cc).astype(np.int32),
                    (np.concatenate(xx),np.concatenate(yy))),
                   shape=(sink+1,sink+1)).tocsr()
    sol=maximum_flow(net,src,sink,method="dinic")
    val=int(sol.flow_value)
    matched=sol.flow[:nl,nl:nl+nr].tocsr()
    assert matched.data.min(initial=0)>=0 and int(matched.sum(dtype=np.int64))==val
    available=[[ [int(W[x]),x] for x in g] for g in right]
    if salt:
        for i,g in enumerate(left):
            g.sort(key=lambda t:((sum(t[1])*2654435761+salt*i)%104729,t[1]))
        for j,g in enumerate(available):
            g.sort(key=lambda t:((t[1]*2246822519+salt*j)%104723,t[1]))
    for i,ls in enumerate(left):
        for ptr in range(matched.indptr[i],matched.indptr[i+1]):
            amt=int(matched.data[ptr])
            rs=available[int(matched.indices[ptr])]
            while amt:
                lc,cl=ls[-1]; rc,v=rs[-1]
                send=min(amt,lc,rc)
                assert send>0
                result.append((send,cl+(v,)))
                if send==lc: ls.pop()
                else: ls[-1][0]-=send
                if send==rc: rs.pop()
                else: rs[-1][0]-=send
                amt-=send
        result.extend((c,cl) for c,cl in ls)
    for rs in available:
        result.extend((c,(v,)) for c,v in rs)
    assert sum(c for c,_ in result)==sum(c for c,_ in bins)+int(W[batch].sum())-val
    return result,(nl,nr,net.nnz)

def verify(bins,possible,W):
    cover=np.zeros(N,dtype=np.int64)
    pairs=[]
    for mult,cl in bins:
        assert mult>0 and len(set(cl))==len(cl)
        for i,v in enumerate(cl):
            cover[v]+=mult
            pairs.extend((v,u) for u in cl[:i])
    assert np.array_equal(cover,np.where(possible,W,0))
    for k in range(0,len(pairs),20000):
        u,v=np.array(pairs[k:k+20000],dtype=np.int32).T
        delta=np.max(P[S[u]]+P[S[v]]-J,axis=1)
        assert np.all(delta<np.maximum(A[u]+A[v],K[u]+K[v]+D[u]+D[v]-13))
    return sum(m for m,_ in bins)

cases=[(3,7,(2,4,7,3)),(6,8,(3,3,8,6)),(2,2,(2,2,7,6)),
       (2,4,(2,3,7,4)),(3,4,(3,3,9,4)),(4,5,(3,3,8,5)),
       (2,2,None),(2,4,None),(3,7,None),(6,8,None),(3,4,None),
       (4,5,None),(12,16,None),(15,20,None)]
record=bytearray()
def vint(x):
    x=int(x)
    while x>=128:
        record.append((x&127)|128); x>>=7
    record.append(x)
closed=set(); best={}
for mode in range(3):
    for p,q,key in cases:
        tag=(p,q,key)
        if tag in closed or time.monotonic()-start>252: continue
        scores=[2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7)]
        B=max(scores)
        W=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
        possible=anchor(key)&(W>0)
        weights=[int(W[possible&m].sum()) for m in products]
        r0=max(range(7),key=lambda j:(weights[j],scores[j],-j))
        if mode==0: order=sorted(range(7),key=lambda j:(-weights[j],j))
        elif mode==1: order=sorted(range(7),key=lambda j:(abs(j-r0),-j))
        else:
            order=[r0]; rest=set(range(7))-{r0}; rem=possible&~products[r0]
            while rest:
                r=max(rest,key=lambda j:(int(W[rem&products[j]].sum()),-j))
                order.append(r); rem &= ~products[r]; rest.remove(r)
        rem=possible.copy(); bins=[]; costs=[]; networks=[]; cutoff=False
        for r in order:
            batch=np.flatnonzero(rem&products[r]); rem &= ~products[r]
            bins,net=insert(bins,batch,W,mode)
            costs.append(sum(m for m,_ in bins)); networks.append(net)
            if time.monotonic()-start>264 and rem.any():
                cutoff=True; break
        if cutoff:
            print("unfinished partition",p,q,key,mode,flush=True); break
        assert not rem.any()
        upper=verify(bins,possible,W)
        lower=max(weights)
        assert lower<=upper
        best[tag]=min(best.get(tag,upper),upper)
        print("p,q,key,mode,radii,partial coloring costs,verified interval,B:",
              p,q,key,mode,order,costs,(lower,upper),B,
              "last quotient:",networks[-1],flush=True)
        if upper<=B:
            closed.add(tag)
            # Actual certificate, not a hash or an assertion about a flow.
            # Header: p,q,hasanchor,[U,V,j,l],upper,number of bins.
            # Then multiplicity,length,sorted delta-coded vertex IDs per bin.
            for x in (p,q,int(key is not None),*(key or ()),upper,len(bins)): vint(x)
            for m,cl in bins:
                vint(m); vint(len(cl)); last=0
                for v in sorted(cl):
                    vint(v-last); last=v
    if time.monotonic()-start>252: break
print("whole zero-sextic graphs closed:",[(p,q) for p,q,key in closed if key is None])
print("best verified coloring upper by case:",[(k,v) for k,v in best.items()])
if record:
    blob=zlib.compress(record,9)
    with tempfile.NamedTemporaryFile(prefix="slack13-color-bins-",suffix=".zlib",delete=False) as f:
        f.write(blob); path=f.name
    assert zlib.decompress(Path(path).read_bytes())==record
    print("actual LEB128 bin certificates:",path,"compressed bytes:",len(blob))
    if len(blob)<6000: print("zlib/base85:",base64.b85encode(blob).decode())
```
