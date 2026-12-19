```python
# Portable replay: a single program regenerates the rectangles, coloring
# bins, and pointwise integer duals. It needs no previous sandbox files.
# Running the decoded program with a new filename writes those literal
# certificates as gzip-compressed JSON lines.
import base64, zlib

source = r'''
import base64, gzip, json, sys, zlib
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb, factorial
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))
def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")

@cache
def graph(d,zero):
    s=d//2
    J=np.arange(d+1,dtype=np.int16)
    P=np.array([[(v&((1<<j)-1)).bit_count() for j in range(d+1)]
                for v in range(1<<d)],dtype=np.int16)
    k=P[:,-1]; peak=(2*P-J).max(axis=1)
    types=[(a,int(v),b) for a in range(s+1-zero) for b in range(s+1-zero-a)
           for v in np.flatnonzero(peak>=np.maximum(2*a,2*k+2*b-d))]
    A,S,D=np.array(types,dtype=np.int32).T
    K=k[S]; F=P[S].T-A; Y=F-(K+D-A)
    prod=np.array([(A+2*r-P[S,2*r]<=r)&(D+K-P[S,2*r+1]<=s-r)
                   for r in range(s+1)])
    assert prod.any(axis=0).all()
    return J,P,A,S,D,K,F,Y,prod

def insert(bins,batch,w,F,Y,d):
    if not len(batch): return bins
    if not bins: return [(int(w[v]),(int(v),)) for v in batch]
    full=(1<<len(batch))-1
    H=[{c:bits(x>=c) for c in range(-32,33)} for x in F[:,batch]]
    Q=[{c:bits(x>=c) for c in range(-32,33)} for x in Y[:,batch]]
    @cache
    def conflict(v):
        good=0
        for j in range(d+1):
            good |= H[j][j-int(F[j,v])]&Q[j][j-d-int(Y[j,v])]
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

def coloring(d,zero,p,q):
    J,P,A,S,D,K,F,Y,prod=graph(d,zero)
    w=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
    sizes=[int(w[m].sum()) for m in prod]; s=d//2
    assert sizes==[2*(L(p+2*r,r)*L(q+2*s-2*r,s-r)
                      -zero*C(p,r)*C(q,s-r)) for r in range(s+1)]
    bins=[]; rem=w>0
    for r in sorted(range(s+1),key=lambda j:(-sizes[j],j)):
        batch=np.flatnonzero(rem&prod[r]); rem &= ~prod[r]
        bins=insert(bins,batch,w,F,Y,d)
    assert not rem.any()
    return bins,max(sizes)

def check_bins(d,zero,p,q,bins):
    J,P,A,S,D,K,*_=graph(d,zero)
    w=[C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)]
    cov=[0]*len(w); cost=tests=0; xs=[]; ys=[]
    def flush():
        if not xs: return
        x=np.array(xs); y=np.array(ys)
        e=(P[S[x]]+P[S[y]]-J).max(axis=1)
        assert np.all(e<np.maximum(A[x]+A[y],K[x]+K[y]+D[x]+D[y]-d))
        xs.clear(); ys.clear()
    for c,cl in bins:
        assert c>0 and 1<=len(cl)<=d//2+1 and len(cl)==len(set(cl))
        cost+=c
        for i,v in enumerate(cl):
            assert 0<=v<len(w)
            cov[v]+=c; xs.extend([v]*i); ys.extend(cl[:i]); tests+=i
        if len(xs)>20000: flush()
    flush()
    assert cov==w
    return cost,tests

layers=[(a,b) for a in range(6) for b in range(6-a)]
def wt(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)
def products(p,q):
    return tuple(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))

# Each encoded six-tuple is (seed1.p,seed1.q,seed2.p,seed2.q,i,j).
# All entries are single-byte unsigned LEB128 values.
pivots=b'c-ke;%aX((2nEnqP=w&CCa$vSUH<<M2k6Zy>JkiOf%PfbOwBC~q-bW)qMr%_Rz?^_ts1mJ!VU{h;!xZSHmTTPS@)+PAtyj4{#<yxi^uX3M*T}rLJhb10*0Qy_KI0r$YICRze!vOF|1OkNP;4)(91=fwOp*ZyOt>JTwK40cC$NKKUYy*Ahoelr%IeMG3^Azw)!Ggu9G&s8EM-)6fPG-n=>WUPTOANaD>yv$Z@+AwOF@*Glb$oB&E46lGfcTay91--NmS_``Y*7O1E7#fo;Gr-KH)tbJgM6J#J@RTBo%aU%G5|=$dymm-2Gu&mFeqdD`e-|D#*Pl`HIF<Z7M=LmBhFC(m%X!*)GS8ZMd7;eDRxjQtNOrX7('

def run(stream=None):
    def emit(*rec):
        if stream is not None:
            stream.write(json.dumps(rec,separators=(',',':'))+'\n')
    small={}; costs={}; nbin=ncheck=0
    seedrows={2:range(2,11),3:[*range(3,15),16],4:[4,5,6,7,9,10,21],
              5:[5,6,7,8,10,11,12,13,14],6:[6,7,8,13],7:[7,9,10,17,39],
              8:[10],9:[12],12:[16],13:[32],15:[20],21:[27]}
    jobs=[(13-2*a-2*b,0,2*a,2*b) for a,b in layers if 0<a<=b]
    jobs += [(13,1,p,q) for p,qq in seedrows.items() for q in qq]
    assert len(jobs)==59
    for d,zero,p,q in jobs:
        bins,low=coloring(d,zero,p,q)
        val,n=check_bins(d,zero,p,q,bins)
        assert val==low
        emit("coloring",d,zero,p,q,val,bins)
        nbin+=len(bins); ncheck+=n
        if zero: costs[p,q]=costs[q,p]=val
        else: small[p//2,q//2]=small[q//2,p//2]=val
    print("verified graphs, bins, internal incompatibility checks:",len(jobs),nbin,ncheck,flush=True)
    H=tuple(small[a,b] if a*b else (8192 if a+b==0 else 2*L(12,6-a-b))
            for a,b in layers)
    assert H==(8192,3172,1588,598,158,26,3172,968,370,112,22,
               1588,370,98,18,598,112,18,158,22,26)
    coeff=[sum(h*factorial(6-a)//factorial(b) for (a,b),h in zip(layers,H)
               if a+b==6-j) for j in range(1,7)]
    def R(x): return sum(Fraction(c,x**j) for j,c in enumerate(coeff,1))
    assert R(482)<1<R(481)
    emit("large-q",H,coeff,str(R(481)),str(R(482)))

    # Verify all finite sextic bounds using arbitrary-precision integers.
    # The per-level Hoffman numerator reduces to the larger of two products
    # of binomial coefficients. This avoids any floating-point densities.
    btab=[[C(n,i) for i in range(8)] for n in range(500)]
    ltab=[[L(n,i) for i in range(8)] for n in range(500)]
    def boundary(p,q,r):
        t=6-r; u=p+2*r; v=q+2*t+1
        return ltab[u][r]*ltab[v][t]+sum(
            max(btab[u][i]*btab[v-1][t],
                btab[u-1][i-1]*btab[v][t+1] if i else 0) for i in range(r+1))
    evaluations=ties=0; gaps=[]
    for q in range(2,487):
        for p in range(2,q+1):
            ps=products(p,q); b=max(ps); ties+=int(ps.count(b)>1)
            for x,y in ((p,q),(q,p)):
                for r in range(7):
                    assert boundary(x,y,r)<=b
                    evaluations+=1
    print("sextic inequalities checked, best-split ties:",evaluations,ties,flush=True)
    emit("finite-sextics",evaluations,ties)

    leaves=[]; nr=npnt=0
    def rect(p,P,q,Q):
        nonlocal nr,npnt
        P,q=min(P,Q),max(q,p)
        if p>P or q>Q: return
        upper=sum(h*w for h,w in zip(H,wt(P,Q)))
        lower=max(products(p,q))
        if upper<=lower:
            emit("rectangle",p,P,q,Q,upper,lower)
            nr+=1; npnt+=sum(Q-max(q,i)+1 for i in range(p,P+1))
        elif p==P and q==Q:
            leaves.append((p,q))
        elif P-p>=Q-q:
            m=(p+P)//2; rect(p,m,q,Q); rect(m+1,P,q,Q)
        else:
            m=(q+Q)//2; rect(p,P,q,m); rect(p,P,m+1,Q)
    rect(2,486,2,486)
    assert (nr,npnt,len(leaves))==(1282,114765,3090)
    W=np.array([wt(*z) for z in leaves],dtype=object)
    B=np.array([max(products(*z)) for z in leaves],dtype=object)
    cap=np.array(H,dtype=object)
    ids=np.arange(len(W))
    # A dual record stores denominator and (oriented seed, numerator)
    # pairs. Residual coefficients always use the just-certified H.
    for seed,c in sorted(costs.items()):
        v=np.array(wt(*seed),dtype=object)
        for j in range(21):
            if not v[j] or not len(ids): continue
            den=int(v[j]); y=W[ids,j]
            val=(c*y+np.maximum(0,den*W[ids]-y[:,None]*v)@cap)//den
            hit=val<=B[ids]
            for t,yy,ub in zip(ids[hit],y[hit],val[hit]):
                emit("dual",*leaves[t],den,[[*seed,int(yy)]],int(ub),int(B[t]))
            ids=ids[~hit]
    single=len(leaves)-len(ids)
    raw=zlib.decompress(base64.b85decode(pivots))
    assert len(raw)==6*106 and max(raw)<128
    for off in range(0,len(raw),6):
        x,y,X,Y,i,j=raw[off:off+6]; u,v=wt(x,y),wt(X,Y)
        delta=u[i]*v[j]-u[j]*v[i]
        assert delta and (x,y) in costs and (X,Y) in costs
        keep=[]
        for t in ids:
            w=W[t]; den=abs(delta); sign=1 if delta>0 else -1
            g=sign*(w[i]*v[j]-w[j]*v[i])
            h=sign*(u[i]*w[j]-u[j]*w[i])
            if min(g,h)<0:
                keep.append(t); continue
            val=(g*costs[x,y]+h*costs[X,Y]+sum(
                m*max(0,den*a-g*b-h*c) for m,a,b,c in zip(H,w,u,v)))//den
            if val>B[t]: keep.append(t)
            else: emit("dual",*leaves[t],den,[[x,y,int(g)],[X,Y,int(h)]],int(val),int(B[t]))
        ids=keep
    print("rectangles, points pruned, scalar duals, two-row duals, open pairs:",
          nr,npnt,single,len(leaves)-single-len(ids),len(ids))
    assert not len(ids)
    assert npnt+len(leaves)==117855

if __name__=="__main__":
    if len(sys.argv)==1: run()
    elif len(sys.argv)==2:
        with gzip.open(sys.argv[1],"xt",encoding="utf-8") as out: run(out)
    else: raise SystemExit("usage: replay.py [new-certificate-file.jsonl.gz]")
'''
# Keep the entire runnable recipe in the printed transcript, including
# table generation, graph binning, the independent bin checker, rectangle
# splitting and the exact numerical duals. No third-party data or /tmp
# archive is needed to reproduce any record.
blob=zlib.compress(source.encode(),9)
print("complete replay program (UTF-8/zlib/base85):",
      base64.b85encode(blob).decode(),flush=True)
ns={"__name__":"replay_verification"}
exec(compile(source,"slack13_replay.py","exec"),ns)
ns["run"]()
```
