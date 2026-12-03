```python
from math import comb
from collections import defaultdict
from functools import cache
from pathlib import Path
import tempfile, time, zlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()
jobs = [
    (7,39,34781818),(9,12,1104886),(4,21,2726457),(13,32,25971091),
    (4,10,301883),(7,17,1960646),(3,16,986052),(2,9,166283),
    (5,11,457008),(5,6,138440),(2,5,49440),(7,9,429701),
    (5,7,178012),(2,10,220082),(4,9,236756),(2,3,24728),
    (4,6,108766),(5,10,368471),(5,12,563166),(4,4,61952),
    (3,3,33800),(3,5,63394),(3,6,85318),(3,8,151392),
    (2,7,94020),(2,8,126160),(2,6,68850)
]
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def L(n,r):
    return sum(C(n,i) for i in range(r+1))
def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")

J=np.arange(14,dtype=np.int16)
P=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)]
            for s in range(8192)],dtype=np.int16)
k=P[:,-1]; peak=(2*P-J).max(axis=1)
types=[(a,int(s),b) for a in range(6) for b in range(6-a)
       for s in np.flatnonzero(peak>=np.maximum(2*a,2*k+2*b-13))]
A,S,D=np.array(types,dtype=np.int32).T
N=len(types); K=k[S]
F=(P[S].T-A).astype(np.int16)
Y=(F-(K+D-A)).astype(np.int16)
prod=np.stack([(A+2*r-P[S,2*r]<=r)&(D+K-P[S,2*r+1]<=6-r)
               for r in range(7)])
assert N==28382 and prod.any(axis=0).all()

def extend(bins,batch,W,mode):
    if not len(batch): return bins
    if not bins: return [(int(W[x]),(int(x),)) for x in batch]
    full=(1<<len(batch))-1
    X,Z=F[:,batch],Y[:,batch]
    hot=[{c:bits(row>=c) for c in range(-32,33)} for row in X]
    cold=[{c:bits(row>=c) for c in range(-32,33)} for row in Z]
    @cache
    def conflict(u):
        compatible=0
        for j in range(14):
            compatible |= hot[j][j-int(F[j,u])] & cold[j][j-13-int(Y[j,u])]
        return full^compatible

    groups=defaultdict(list); out=[]
    for mult,cl in bins:
        m=full
        for u in cl:
            m &= conflict(u)
            if not m: break
        if m: groups[m].append([mult,cl])
        else: out.append((mult,cl))
    conflict.cache_clear()
    if not groups:
        return bins+[(int(W[x]),(int(x),)) for x in batch]

    masks=sorted(groups); left=[groups[m] for m in masks]
    supply=np.array([sum(c for c,_ in g) for g in left],dtype=np.int64)
    nl=len(left); nbytes=(len(batch)+7)//8
    packed=np.frombuffer(b"".join(m.to_bytes(nbytes,"little") for m in masks),
                         dtype=np.uint8).reshape(nl,nbytes)
    col=defaultdict(list)
    for begin in range(0,nbytes,64):
        block=np.unpackbits(packed[:,begin:begin+64],axis=1,bitorder="little")
        sig=np.packbits(block.T,axis=1,bitorder="little")
        for i,row in enumerate(sig):
            j=8*begin+i
            if j==len(batch): break
            col[row.tobytes()].append(int(batch[j]))
    sigs=sorted(col); right=[col[s] for s in sigs]
    nr=len(right); src=nl+nr; sink=src+1
    demand=np.array([sum(int(W[x]) for x in g) for g in right],dtype=np.int64)
    xx=[np.full(nl,src,dtype=np.int32),nl+np.arange(nr,dtype=np.int32)]
    yy=[np.arange(nl,dtype=np.int32),np.full(nr,sink,dtype=np.int32)]
    cc=[supply,demand]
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
    flow=sol.flow[:nl,nl:nl+nr].tocsr()
    assert flow.data.min(initial=0)>=0
    assert int(flow.sum(dtype=np.int64))==int(sol.flow_value)
    available=[[[int(W[x]),x] for x in g] for g in right]
    if mode:
        for i,g in enumerate(left):
            g.sort(key=lambda t:((sum(t[1])*2654435761+mode*i)%104729,t[1]))
        for j,g in enumerate(available):
            g.sort(key=lambda t:((t[1]*2246822519+mode*j)%104723,t[1]))
    for i,ls in enumerate(left):
        for ptr in range(flow.indptr[i],flow.indptr[i+1]):
            amt=int(flow.data[ptr])
            rs=available[int(flow.indices[ptr])]
            while amt:
                lc,cl=ls[-1]; rc,v=rs[-1]
                send=min(amt,lc,rc); assert send>0
                out.append((send,cl+(v,)))
                if send==lc: ls.pop()
                else: ls[-1][0]-=send
                if send==rc: rs.pop()
                else: rs[-1][0]-=send
                amt-=send
        out.extend((c,cl) for c,cl in ls)
    for rs in available: out.extend((c,(v,)) for c,v in rs)
    assert sum(c for c,_ in out)==sum(c for c,_ in bins)+int(W[batch].sum())-int(sol.flow_value)
    return out

# The verifier below consumes only serialized bins, not the flow graph,
# bin-generation code, computed optimum, or solver status.
def put(buf,x):
    x=int(x)
    assert x>=0
    while x>=128:
        buf.append((x&127)|128); x>>=7
    buf.append(x)
def getit(buf):
    x=s=0
    for b in buf:
        x |= (b&127)<<s
        if b&128: s+=7
        else:
            yield x
            x=s=0
    assert s==0
def serialize(p,q,ub,bins):
    buf=bytearray()
    for x in (p,q,0,ub,len(bins)): put(buf,x)
    for mult,cl in bins:
        put(buf,mult); put(buf,len(cl)); last=0
        for v in sorted(cl):
            put(buf,v-last); last=v
    return buf
def verify_one(buf):
    it=getit(buf)
    p,q,flag,ub,count=(next(it) for _ in range(5))
    assert flag==0
    coverage=np.zeros(N,dtype=np.int64)
    cost=0; pairs=[]; checked=0
    def check():
        if not pairs: return 0
        x,y=np.array(pairs,dtype=np.int32).T
        delta=np.max(P[S[x]]+P[S[y]]-J,axis=1)
        assert np.all(delta<np.maximum(A[x]+A[y],K[x]+K[y]+D[x]+D[y]-13))
        n=len(pairs); pairs.clear()
        return n
    for _ in range(count):
        mult,n=next(it),next(it)
        assert mult>0 and 1<=n<=7
        cl=[]; v=0
        for j in range(n):
            gap=next(it); assert j==0 or gap>0
            v+=gap; assert v<N
            coverage[v]+=mult
            pairs.extend((v,u) for u in cl); cl.append(v)
        cost+=mult
        if len(pairs)>=20000: checked+=check()
    checked+=check()
    assert next(it,None) is None and cost==ub
    W=np.array([C(p,a)*C(q,b) for a,_,b in types],dtype=np.int64)
    assert np.array_equal(coverage,W)
    return p,q,cost,checked

success={}; best={}; record=bytearray()
for mode in range(3):
    for p,q,threshold in jobs:
        if (p,q) in success or time.monotonic()-start>252: continue
        W=np.array([C(p,a)*C(q,b) for a,_,b in types],dtype=np.int64)
        scores=[2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7)]
        trunc=[int(W[m].sum()) for m in prod]
        assert trunc==[b-2*C(p,r)*C(q,6-r) for r,b in enumerate(scores)]
        lower=max(trunc); possible=W>0
        r0=max(range(7),key=lambda j:(trunc[j],scores[j],-j))
        if mode==0: order=sorted(range(7),key=lambda j:(-trunc[j],j))
        elif mode==1: order=sorted(range(7),key=lambda j:(abs(j-r0),-j))
        else:
            order=[r0]; rest=set(range(7))-{r0}; rem=possible&~prod[r0]
            while rest:
                r=max(rest,key=lambda j:(int(W[rem&prod[j]].sum()),-j))
                order.append(r); rem &= ~prod[r]; rest.remove(r)
        rem=possible.copy(); bins=[]
        for r in order:
            batch=np.flatnonzero(rem&prod[r]); rem &= ~prod[r]
            bins=extend(bins,batch,W,mode)
            if time.monotonic()-start>266 and rem.any(): break
        if rem.any(): break
        upper=sum(c for c,_ in bins)
        raw=serialize(p,q,upper,bins)
        pp,qq,cost,npairs=verify_one(raw)
        assert (pp,qq,cost)==(p,q,upper) and lower<=upper
        best[p,q]=min(upper,best.get((p,q),upper))
        if upper<=threshold:
            success[p,q]=upper
            record.extend(raw)
        print("p,q,mode,lower,verified upper,needed upper,bins,incompatible pairs checked:",
              p,q,mode,lower,upper,threshold,len(bins),npairs,flush=True)
    if len(success)==len(jobs) or time.monotonic()-start>252: break

print("verified seed inequalities:",len(success),"of",len(jobs))
print("still needed:",[(p,q,t,best.get((p,q))) for p,q,t in jobs if (p,q) not in success])
if record:
    blob=zlib.compress(record,6)
    with tempfile.NamedTemporaryFile(prefix="slack13-27-seed-bins-",suffix=".zlib",delete=False) as out:
        out.write(blob); path=out.name
    assert zlib.decompress(Path(path).read_bytes())==record
    print("actual bin certificate archive, same record layout as turn 10:",
          path,len(blob),"compressed bytes")
print("seed upper bounds to substitute into the integer duals:",sorted(success.items()))
```
