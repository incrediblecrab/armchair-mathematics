```python
from math import comb
from functools import cache
from collections import defaultdict
import time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

start=time.monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=(8192,3172,1588,598,158,26,3172,968,370,112,22,
   1588,370,98,18,598,112,18,158,22,26)
@cache
def weight(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)
@cache
def scores(p,q):
    return tuple(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))
def trunc(p,q):
    return max(b-2*C(p,r)*C(q,6-r) for r,b in enumerate(scores(p,q)))
old={(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),
     (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),
     (3,12),(3,13),(3,14),(3,16),(4,4),(4,5),(4,6),(4,7),(4,9),
     (4,10),(4,21),(5,5),(5,6),(5,7),(5,10),(5,11),(5,12),
     (6,6),(6,7),(6,8),(7,9),(7,17),(7,39),(9,12),(12,16),
     (13,32),(15,20),(21,27)}
assert len(old)==46
targets=[]
def rect(p,P,q,Q):
    P,q=min(P,Q),max(q,p)
    if p>P or q>Q: return
    if sum(c*h for c,h in zip(weight(P,Q),H))<=max(scores(p,q)): return
    if p==P and q==Q: targets.append((p,q)); return
    if P-p>=Q-q:
        m=(p+P)//2; rect(p,m,q,Q); rect(m+1,P,q,Q)
    else:
        m=(q+Q)//2; rect(p,P,q,m); rect(p,P,m+1,Q)
rect(2,486,2,486)
targets.sort()
assert len(targets)==3090
W=np.array([weight(*z) for z in targets],dtype=np.int64)
B=np.array([max(scores(*z)) for z in targets],dtype=np.int64)

# The entire interpolation proof is the following ONE-row inequality.
# No inverse, LP, special pivot list, or precomputed dual is needed.
def scalar(z,c,idx):
    wt=W[idx]; b=B[idx]; hit=np.zeros(len(idx),dtype=bool)
    for x,y in sorted({z,z[::-1]}):
        v=np.array(weight(x,y),dtype=np.int64)
        maxv=int(v.max())
        large=max(int(wt.max())*(c+sum(H)*maxv),maxv*(1+int(b.max())))>=2**63
        w=wt.astype(object) if large else wt
        v=v.astype(object) if large else v
        limit=b.astype(object) if large else b
        for j in np.flatnonzero(v):
            den=int(v[j]); a=w[:,j]
            numerator=a*c+np.maximum(0,den*w-a[:,None]*v)@np.array(H)
            hit|=numerator<den*(limit+1)
    return hit
idx=np.arange(len(targets))
prev={z:scalar(z,trunc(*z),idx) for z in sorted(old)}
left=idx[~np.any(list(prev.values()),axis=0)]
assert len(left)==191
# Proposed targets are used only for choosing jobs. No proposed upper
# bound is credited until its integer bins have been checked.
choices={}
for i in left:
    z=targets[i]
    choices[z]=scalar(z,trunc(*z),left)
pending=np.ones(len(left),dtype=bool)
plan=[]
while pending.any():
    z=min(choices,key=lambda z:(-int((choices[z]&pending).sum()),z))
    h=choices.pop(z)&pending
    assert h.any()
    plan.append((z,int(h.sum())))
    pending &= ~h
print("additional one-row jobs and new target counts:",plan,flush=True)

# Generate certificates with the same deterministic bin insertion as
# turn 16. The checker uses only the original prefix formula and checks
# exact weight coverage, so maximality of any computed flow is unnecessary.
J=np.arange(14,dtype=np.int16)
P=np.array([[(v&((1<<j)-1)).bit_count() for j in range(14)]
            for v in range(8192)],dtype=np.int16)
k=P[:,-1]; peak=(2*P-J).max(axis=1)
types=[(a,int(v),b) for a,b in layers
       for v in np.flatnonzero(peak>=np.maximum(2*a,2*k+2*b-13))]
A,S,D=np.array(types,dtype=np.int32).T; K=k[S]
F=P[S].T-A; Y=F-(K+D-A)
prod=np.array([(A+2*r-P[S,2*r]<=r)&(D+K-P[S,2*r+1]<=6-r)
               for r in range(7)])
assert len(S)==28382 and prod.any(axis=0).all()
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def insert(bins,batch,w):
    if not len(batch): return bins
    if not bins: return [(int(w[v]),(int(v),)) for v in batch]
    full=(1<<len(batch))-1
    hot=[{c:bits(x>=c) for c in range(-32,33)} for x in F[:,batch]]
    cold=[{c:bits(x>=c) for c in range(-32,33)} for x in Y[:,batch]]
    @cache
    def conflict(v):
        good=0
        for j in range(14):
            good|=hot[j][j-int(F[j,v])]&cold[j][j-13-int(Y[j,v])]
        return full^good
    groups=defaultdict(list); out=[]
    for mult,cl in bins:
        m=full
        for v in cl:
            m &= conflict(v)
            if not m: break
        if m: groups[m].append([mult,cl])
        else: out.append((mult,cl))
    conflict.cache_clear()
    if not groups:
        return bins+[(int(w[v]),(int(v),)) for v in batch]
    keys=sorted(groups); left=[groups[m] for m in keys]
    supply=np.array([sum(c for c,_ in g) for g in left],dtype=np.int64)
    nl=len(keys); nb=(len(batch)+7)//8
    packed=np.frombuffer(b"".join(m.to_bytes(nb,"little") for m in keys),
                         dtype=np.uint8).reshape(nl,nb)
    columns=defaultdict(list)
    for begin in range(0,nb,64):
        block=np.unpackbits(packed[:,begin:begin+64],axis=1,bitorder="little")
        sig=np.packbits(block.T,axis=1,bitorder="little")
        for j,row in enumerate(sig):
            k=8*begin+j
            if k==len(batch): break
            columns[row.tobytes()].append(int(batch[k]))
    sigs=sorted(columns); right=[columns[s] for s in sigs]
    nr=len(right); src=nr+nl; sink=src+1
    demand=np.array([sum(int(w[v]) for v in g) for g in right],dtype=np.int64)
    xx=[np.full(nl,src,dtype=np.int32),nl+np.arange(nr,dtype=np.int32)]
    yy=[np.arange(nl,dtype=np.int32),np.full(nr,sink,dtype=np.int32)]
    cc=[supply,demand]
    for j,key in enumerate(sigs):
        ii=np.flatnonzero(np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                                       bitorder="little")[:nl])
        if ii.size:
            xx.append(ii); yy.append(np.full(len(ii),nl+j,dtype=np.int32))
            cc.append(np.minimum(supply[ii],demand[j]))
    assert max(int(demand.max()),int(supply.max()))<2**31
    net=coo_matrix((np.concatenate(cc).astype(np.int32),
                    (np.concatenate(xx),np.concatenate(yy))),
                   shape=(sink+1,sink+1)).tocsr()
    f=maximum_flow(net,src,sink,method="dinic").flow[:nl,nl:nl+nr].tocsr()
    avail=[[[int(w[v]),v] for v in g] for g in right]
    for i,ls in enumerate(left):
        for ptr in range(f.indptr[i],f.indptr[i+1]):
            amt=int(f.data[ptr]); assert amt>=0
            rs=avail[int(f.indices[ptr])]
            while amt:
                lc,cl=ls[-1]; rc,v=rs[-1]
                send=min(lc,rc,amt); assert send>0
                out.append((send,cl+(v,)))
                if send==lc: ls.pop()
                else: ls[-1][0]-=send
                if send==rc: rs.pop()
                else: rs[-1][0]-=send
                amt-=send
        out.extend((c,cl) for c,cl in ls)
    for g in avail: out.extend((c,(v,)) for c,v in g)
    return out

audited={}; aggregate=[0,0]
for z,ncovered in plan:
    if time.monotonic()-start>251: break
    p,q=z
    w=np.array([C(p,a)*C(q,b) for a,_,b in types],dtype=np.int64)
    sizes=[int(w[m].sum()) for m in prod]
    assert max(sizes)==trunc(p,q)
    bins=[]; rem=w>0
    for r in sorted(range(7),key=lambda j:(-sizes[j],j)):
        batch=np.flatnonzero(rem&prod[r]); rem&=~prod[r]
        bins=insert(bins,batch,w)
    assert not rem.any()
    cov=[0]*len(S); xs=[]; ys=[]; tests=0; cost=0
    def flush():
        if not xs: return
        x=np.array(xs); y=np.array(ys)
        e=(P[S[x]]+P[S[y]]-J).max(axis=1)
        assert np.all(e<np.maximum(A[x]+A[y],K[x]+K[y]+D[x]+D[y]-13))
        xs.clear(); ys.clear()
    for c,cl in bins:
        assert c>0 and len(set(cl))==len(cl)
        cost+=c
        for j,v in enumerate(cl):
            cov[v]+=c; xs.extend([v]*j); ys.extend(cl[:j]); tests+=j
        if len(xs)>20000: flush()
    flush()
    assert cov==w.tolist() and cost>=max(sizes)
    audited[z]=cost
    aggregate[0]+=len(bins); aggregate[1]+=tests
    print("seed p,q,product lower,verified coloring upper,#bins:",
          p,q,max(sizes),cost,len(bins),flush=True)

# Minimize the number of replay jobs by discarding redundant old/new
# seed rows. Verify coverage of every target again after each deletion.
covers={**prev,**{z:scalar(z,c,idx) for z,c in audited.items()}}
uncovered=idx[~np.any(list(covers.values()),axis=0)]
print("unresolved by scalar-only certificate:",len(uncovered),
      [targets[i] for i in uncovered])
print("new audited bin and pair counts:",aggregate)
if not len(uncovered):
    pending=np.ones(len(idx),dtype=bool); chosen=[]
    while pending.any():
        z=min(covers,key=lambda z:(-int((covers[z]&pending).sum()),z))
        assert np.any(covers[z]&pending)
        chosen.append(z); pending &= ~covers[z]
    for z in chosen[::-1]:
        trial=[t for t in chosen if t!=z]
        if np.all(np.any([covers[t] for t in trial],axis=0)): chosen=trial
    print("SCALAR CERTIFICATE: sorted unoriented seeds with their verified upper;",
          "try both orientations and all nonzero layer pivots:",
          [(p,q,audited.get((p,q),trunc(p,q))) for p,q in sorted(chosen)])
    print("seed count:",len(chosen),"new seeds still needed in final certificate:",
          len(set(chosen)-old))
```

