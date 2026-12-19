```python
from math import comb
from functools import cache
from collections import defaultdict, Counter
from pathlib import Path
import tempfile, time, zlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def benchmark(d,p,q):
    if not p or not q:
        if not (p or q):
            return 1 << d
        return (1 << (d%2))*L(max(p,q)+2*(d//2),d//2)
    s=d//2
    return (1 << (d%2))*max(L(p+2*r,r)*L(q+2*(s-r),s-r) for r in range(s+1))

layers=[(a,b) for a in range(6) for b in range(6-a)]
H=[8192,3172,1588,598,158,26,3172,968,370,112,22,
   1588,370,98,18,598,112,18,158,22,26]
def weight(p,q):
    return [C(p,a)*C(q,b) for a,b in layers]

def integers(buf):
    x=shift=0
    for b in buf:
        x |= (b&127)<<shift
        if b&128:
            shift+=7
        else:
            yield x
            x=shift=0
    assert shift==0

def put(buf,x):
    x=int(x)
    assert x>=0
    while x>=128:
        buf.append((x&127)|128)
        x>>=7
    buf.append(x)

@cache
def graph(d,zero):
    J=np.arange(d+1,dtype=np.int16)
    P=np.array([[(s&((1<<j)-1)).bit_count() for j in range(d+1)]
                for s in range(1<<d)],dtype=np.int16)
    K=P[:,-1]; peak=(2*P-J).max(axis=1)
    deg=d//2-int(zero)
    vertices=[(a,int(s),b) for a in range(deg+1) for b in range(deg-a+1)
              for s in np.flatnonzero(peak>=np.maximum(2*a,2*K+2*b-d))]
    A,S,D=np.array(vertices,dtype=np.int32).T
    return J,P,A,S,D,K[S]

def audit_bins(it,d,zero,p,q,key,cost,count):
    J,P,A,S,D,K=graph(d,zero)
    n=len(A)
    cov=np.zeros(n,dtype=np.int64)
    xs=[]; ys=[]; total=0; tests=0
    def flush():
        if not xs: return
        x=np.array(xs); y=np.array(ys)
        h=(P[S[x]]+P[S[y]]-J).max(axis=1)
        assert np.all(h<np.maximum(A[x]+A[y],K[x]+K[y]+D[x]+D[y]-d))
        xs.clear(); ys.clear()
    for _ in range(count):
        mult,length=next(it),next(it)
        assert mult>0 and 1<=length<=1+d//2
        total+=mult; v=0; cl=[]
        for j in range(length):
            dv=next(it); assert j==0 or dv>0
            v+=dv; assert v<n
            cov[v]+=mult
            xs.extend([v]*j); ys.extend(cl); cl.append(v)
        tests+=length*(length-1)//2
        if len(xs)>20000: flush()
    flush()
    W=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
    if key is not None:
        u,v,j,l=key
        ok=((A<=u)&(D<=v)&(K>=A+u)&(K<=13-D-v)
            &((A<u)|(K>=j))&((D<v)|(K<=l))
            &(P[S,j]>=A+u)&(13-j-K+P[S,j]>=D)
            &(P[S,l]>=A)&(13-l-K+P[S,l]>=D+v))
        W=W*ok
    assert total==cost and np.array_equal(cov,W)
    return tests

# Read only the three named certificate files, if this sandbox retained
# them. Never treat a missing file as an audited certificate.
archive_names=[
    "/tmp/slack13-color-bins-lcwn89ut.zlib",
    "/tmp/slack13-27-seed-bins-yc9kr3y7.zlib",
    "/tmp/slack13-interpolation-8hnj7_ff.zlib",
]
available=[Path(n).is_file() for n in archive_names]
print("previous bin, new bin, dual archives accessible:",available,flush=True)
certified={}
for name,exists in zip(archive_names[:2],available):
    if not exists: continue
    it=integers(zlib.decompress(Path(name).read_bytes()))
    records=tests=0
    while (p:=next(it,None)) is not None:
        q,flag=next(it),next(it)
        key=tuple(next(it) for _ in range(4)) if flag else None
        ub,n=next(it),next(it)
        tests+=audit_bins(it,13,True,p,q,key,ub,n)
        if key is None:
            certified[p,q]=certified[q,p]=ub
        records+=1
    print("independent archive audit:",Path(name).name,records,"records,",
          tests,"pairwise incompatibilities checked",flush=True)

needed=set()
def smaller_input(d,p,q):
    if min(p,q)>=2:
        needed.add((d,min(p,q),max(p,q)))

for (a,b),value in zip(layers,H):
    assert benchmark(13-2*a-2*b,2*a,2*b)==value
    smaller_input(13-2*a-2*b,2*a,2*b)

if available[2]:
    it=integers(zlib.decompress(Path(archive_names[2]).read_bytes()))
    den,nrows=next(it),next(it)
    assert den==1<<40
    rows=[]
    for _ in range(nrows):
        kind=next(it)
        assert kind in (0,1,2)
        tag=tuple(next(it) for _ in range(4 if kind==0 else 2))
        rhs,was_verified=next(it),next(it)
        rows.append((kind,tag,rhs))
    n=next(it); assert n==380
    exact=missing=0; missing_seeds=set(); tight=[]
    for _ in range(n):
        p,q,stored,nt=(next(it) for _ in range(4))
        coeff=[0]*21; fee=0; covered=True
        for t in range(nt):
            rid,y=next(it),next(it); kind,tag,b=rows[rid]
            if kind==0:
                u,v,m,k=tag
                x,z=m+2*u,k+2*v
                d=13-2*u-2*v
                assert d<=9 and b==benchmark(d,x,z)
                smaller_input(d,x,z)
                row=[C(m,a-u)*C(k,b0-v) for a,b0 in layers]
            else:
                x,z=tag; row=weight(x,z)
                if kind==1:
                    assert min(x,z)==1 and b==2*L(max(x,z)+12,6)
                elif (x,z) in certified:
                    assert certified[x,z]<=b
                else:
                    covered=False; missing_seeds.add(tuple(sorted((x,z))))
            fee+=y*b
            for j,c in enumerate(row): coeff[j]+=y*c
        val=(fee+sum(h*max(0,den*w-c) for h,w,c in
                     zip(H,weight(p,q),coeff)))//den
        assert val==stored and val<=benchmark(13,p,q)
        tight.append((benchmark(13,p,q)-val,p,q,val))
        exact+=covered; missing+=not covered
    assert next(it,None) is None
    print("380 exact dual evaluations; with all seed files audited:",exact,
          "missing seed files for:",missing,"targets;",
          "tightest (slack,p,q,upper):",sorted(tight)[:12],flush=True)
    if missing_seeds: print("missing seed pairs:",sorted(missing_seeds))
else:
    # Certify a superset of every smaller-slack input that turn 11 could
    # reference. This does not depend on archived transcripts at slack 9.
    for u,v in layers:
        if u+v<2: continue
        for m in (0,1,2,3,5,8,13,22,36):
            for k in (0,1,2,3,5,8,13,22,36):
                d=13-2*u-2*v
                row=[C(m,a-u)*C(k,b-v) for a,b in layers]
                if sum(h*c for h,c in zip(H,row))>benchmark(d,m+2*u,k+2*v):
                    smaller_input(d,m+2*u,k+2*v)

# Independently certify the smaller-slack numerical inputs themselves.
# Here the weighted coloring covers the FULL graph INCLUDING top types.
# No smaller intersection-union result is used by this construction.
def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")

@cache
def data(d):
    J,P,A,S,D,K=graph(d,False); rmax=d//2
    prod=np.array([(A+2*r-P[S,2*r]<=r)&(D+K-P[S,2*r+1]<=rmax-r)
                   for r in range(rmax+1)])
    assert prod.any(axis=0).all()
    conflict=[]
    for i in range(len(S)):
        h=(P[S]+P[S[i]]-J).max(axis=1)
        bad=h<np.maximum(A+A[i],K+K[i]+D+D[i]-d)
        assert not bad[i]
        conflict.append(bits(bad))
    return A,D,prod,conflict

def extend(bins,batch,W,conf):
    if not len(batch): return bins
    if not bins: return [(int(W[x]),(int(x),)) for x in batch]
    batch=list(map(int,batch)); rem=sum(1<<x for x in batch)
    groups=defaultdict(list); out=[]
    for mult,cl in bins:
        c=rem
        for v in cl:
            c&=conf[v]
            if not c: break
        if c: groups[c].append([mult,cl])
        else: out.append((mult,cl))
    if not groups:
        return bins+[(int(W[x]),(x,)) for x in batch]
    masks=sorted(groups); nl=len(masks); nr=len(batch)
    src=nl+nr; sink=src+1
    ix={v:j for j,v in enumerate(batch)}
    xx=[]; yy=[]; cc=[]
    for i,c in enumerate(masks):
        cap=sum(a for a,_ in groups[c])
        xx.append(src); yy.append(i); cc.append(cap)
        while c:
            bit=c&-c; v=bit.bit_length()-1; c^=bit
            xx.append(i); yy.append(nl+ix[v]); cc.append(min(cap,int(W[v])))
    for j,v in enumerate(batch):
        xx.append(nl+j); yy.append(sink); cc.append(int(W[v]))
    assert max(cc)<2**31
    net=coo_matrix((np.array(cc,dtype=np.int32),(xx,yy)),shape=(sink+1,sink+1)).tocsr()
    f=maximum_flow(net,src,sink,method="dinic").flow[:nl,nl:nl+nr].tocsr()
    leftW=[int(W[x]) for x in batch]
    for i,m in enumerate(masks):
        g=groups[m]
        for ptr in range(f.indptr[i],f.indptr[i+1]):
            amt=int(f.data[ptr]); j=int(f.indices[ptr]); assert amt>=0
            leftW[j]-=amt; assert leftW[j]>=0
            while amt:
                cap,cl=g[-1]; take=min(cap,amt)
                out.append((take,cl+(batch[j],)))
                if take==cap: g.pop()
                else: g[-1][0]-=take
                amt-=take
        out.extend((cap,cl) for cap,cl in g)
    out.extend((cap,(v,)) for cap,v in zip(leftW,batch) if cap)
    return out

print("distinct nontrivial dimension/parameter input jobs by slack:",
      sorted(Counter(d for d,p,q in needed).items()),flush=True)
archive=bytearray(); done=Counter(); failed=[]; tested=set()
for d,p,q in sorted(needed):
    if time.monotonic()-start>252: break
    A,D,prod,conf=data(d)
    W=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
    objective=benchmark(d,p,q)
    sizes=[int(W[m].sum()) for m in prod]
    assert max(sizes)==objective
    r0=sizes.index(objective)
    ord1=sorted(range(len(prod)),key=lambda r:(-sizes[r],r))
    orders=[ord1,sorted(ord1,key=lambda r:(abs(r-r0),-r)),
            sorted(ord1,key=lambda r:(abs(r-r0),r))]
    best=None
    for order in orders:
        bins=[]; mask=W>0
        for r in order:
            batch=np.flatnonzero(mask&prod[r]); mask&=~prod[r]
            bins=extend(bins,batch,W,conf)
        assert not mask.any()
        upper=sum(c for c,_ in bins)
        best=upper if best is None else min(best,upper)
        if upper!=objective: continue
        # Serialize first, then verify using the prefix test, without the
        # conflict rows or the inferred optimality of the max-flow solver.
        buf=bytearray()
        for x in (d,p,q,upper,len(bins)): put(buf,x)
        for c,cl in bins:
            put(buf,c); put(buf,len(cl)); last=0
            for v in sorted(cl):
                put(buf,v-last); last=v
        it=integers(buf)
        dd,x,y,b,n=(next(it) for _ in range(5))
        audit_bins(it,dd,False,x,y,None,b,n)
        assert next(it,None) is None
        archive.extend(buf); done[d]+=1
        break
    else:
        failed.append((d,p,q,best,objective))
    tested.add((d,p,q))
print("audited full-graph input certificates by slack:",sorted(done.items()),
      "failed:",len(failed),"unattempted:",len(needed-tested))
if failed: print("failed jobs (d,p,q,upper,required):",failed)
if needed-tested: print("unattempted jobs:",sorted(needed-tested))
if archive:
    compressed=zlib.compress(archive,7)
    with tempfile.NamedTemporaryFile(prefix="slack13-auxiliary-input-bins-",
                                     suffix=".zlib",delete=False) as out:
        out.write(compressed); path=out.name
    assert zlib.decompress(Path(path).read_bytes())==archive
    print("auxiliary bin certificate archive, records (d,p,q,cost,#bins) then bins:",
          path,len(compressed),"bytes")
```
