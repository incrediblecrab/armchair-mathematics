```python
import numpy as np
from collections import Counter
from functools import lru_cache
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from time import monotonic

# Branch on orbit membership, with a threshold-dependent shattering bound.
# If G has size >=s and omits trace t on face S, then the allowed poset
# with all providers of t removed must still have width >=s.
def run(m=15):
    start=monotonic()
    pw=[1]
    for _ in range(15):
        u=2*pw[-1]; pw.append(u^(19 if u&16 else 0))
    assert len(set(pw[:-1]))==15 and pw[-1]==1
    lg={a:i for i,a in enumerate(pw[:-1])}
    p=np.array([[b if x==0 else b^pw[(lg[x]+e)%15] for x in range(16)]
                for b in range(16) for e in range(0,15,15//m)],dtype=np.int32)
    tab=[]
    for off in (0,8):
        v=np.zeros((256,len(p)),dtype=np.uint16)
        for t in range(1,256):
            v[t]=v[t&(t-1)]|(1<<p[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    oid=np.full(65536,-1,dtype=np.int32); reps=[]; w=[]
    for s in range(65536):
        if oid[s]<0:
            orb=np.unique(tab[0][s&255]|tab[1][s>>8])
            oid[orb]=len(w); reps.append(s); w.append(len(orb))
    n=len(w); ALL=(1<<n)-1
    def bits(a):
        while a:
            b=a&-a; yield b.bit_length()-1; a-=b
    def sub(s):
        a=[0]
        while s:
            b=s&-s; s-=b; a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def mask(it): return sum(1<<int(i) for i in it)
    ranks=[v.bit_count() for v in reps]
    rankmask=[mask(i for i in range(n) if ranks[i]==k) for k in range(17)]
    classes=[(k,mask(i for i in range(n) if w[i]==k)) for k in sorted(set(w))]
    def weight(A): return sum(v*(A&c).bit_count() for v,c in classes)
    comp=[]; row=[]; col=[]; dat=[]
    for i,wi in enumerate(w):
        row.append(2*n); col.append(i); dat.append(wi)
    for i,wi in enumerate(w):
        row.append(n+i); col.append(2*n+1); dat.append(wi)
    for i,s in enumerate(reps):
        comp.append(mask(np.unique(np.r_[oid[sub(s)],oid[s|sub(65535^s)]])))
        row.append(n+i); col.append(i); dat.append(65537)
        for j in np.unique(oid[[s|(1<<k) for k in range(16) if not s>>k&1]]):
            row.append(i); col.append(n+int(j)); dat.append(65537)
    row=np.array(row); col=np.array(col); dat=np.array(dat,dtype=np.int32)
    graph=csr_matrix((dat,(row,col)),shape=(2*n+2,2*n+2))
    def loc(r,c):
        lo=graph.indptr[r]
        return lo+np.searchsorted(graph.indices[lo:graph.indptr[r+1]],c)
    source=np.array([loc(2*n,i) for i in range(n)])
    sink=np.array([loc(n+i,2*n+1) for i in range(n)])
    base=np.array(w,dtype=np.int32)
    @lru_cache(maxsize=80000)
    def width(A):
        v=base*np.unpackbits(np.frombuffer(A.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n]
        graph.data[source]=v; graph.data[sink]=v
        return int(v.sum())-int(maximum_flow(graph,2*n,2*n+1).flow_value)
    assert width(ALL)==12870
    faces=[]
    for i,s in enumerate(reps):
        if ranks[i] not in (7,8): continue
        a=sub(s); b=sub(65535^s)
        hits=np.zeros((len(a),n),dtype=np.bool_)
        hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=True
        P=[int.from_bytes(r.tobytes(),'little') for r in
           np.packbits(hits,axis=1,bitorder='little')]
        # A bigger provider set can only cost more to forbid.
        seq=sorted(set(P),key=int.bit_count); Q=[]
        for t in seq:
            if not any((t&u)==u for u in Q): Q.append(t)
        faces.append((ranks[i],w[i],s,Q))
    print('order',m,'root exact single-trace widths...',flush=True)
    root={t:width(ALL^t) for k,v,s,P in faces for t in P}
    faces=[(k,v,s,sorted([(t,root[t]) for t in P if root[t]>8008],
                          key=lambda a:-a[1])) for k,v,s,P in faces]
    print('distinct trace cuts',len(root),'retained sizes of option lists',
          {k:dict(Counter(len(P) for j,v,s,P in faces if j==k))
           for k in (7,8)},'seconds',round(monotonic()-start,2),flush=True)

    # Disjoint cases by occupied minimum and maximum ranks. For a positive
    # Delta, each of these ranks has at least one selected orbit; fixing
    # a pair rules out both of their comparability neighborhoods.
    # Complementing permits min+max <=16. Pure ranks are already excluded
    # by the exact shifted-layer certificate. LYM excludes ranges that
    # do not meet {7,8,9}.
    ranges=[]
    for a in range(8+1):
        for b in range(a+1,17-a):
            if b<7 or a>9: continue
            U=sum(rankmask[a:b+1])
            cases={}
            for i in bits(rankmask[a]):
                for j in bits(rankmask[b]&~comp[i]):
                    pins=(1<<i)|(1<<j)
                    V=(U&~(comp[i]|comp[j]))|pins
                    if width(V)>8008: cases[(i,j)]=V
            if cases: ranges.append((a,b,cases))
    print('endpoint-pin cases with width>8008',
          [(a,b,len(C)) for a,b,C in ranges],flush=True)

    # Upper bound comes from monotonically increasing hypothetical size.
    # A cut inconsistent with the pins is unavailable; all other cuts
    # have a root width. Tighten *only* cuts that could affect the result.
    # The size cap 11440 is the supplied n=2d+2 theorem. Also report
    # cases where the computation itself improves this cap.
    def check(V,pins):
        hi=min(width(V),11440)
        opts=[(k,v,[(t,u) for t,u in P if not t&pins]) for k,v,s,P in faces]
        for k,v,P in opts:
            if k==8:
                hi=min(hi,max((u for t,u in P),default=0))
        if hi<=8008: return hi,True,0
        # Traverse intervals of possible h7. A size >=lo is necessary
        # for Delta>0. Recompute newly forced 7-faces to a fixed point.
        lo=8009; calls=0
        while lo<=hi:
            h=0
            for k,v,P in opts:
                if k==7 and not any(u>=lo for t,u in P): h+=v
            new=8009+3*h//10
            if new<=lo: break
            lo=new
        if lo>hi: return hi,True,calls
        # Cheap upper bound: size <= sum of per-rank masses is weak,
        # but max(width(V intersect rank prefix)+remaining mass, ...)
        # is unnecessary: the exact flow is quick on this orbit poset.
        newopts=[]
        for k,v,P in opts:
            L=[]
            for t,u in P:
                if u>=lo:
                    calls+=1
                    h=min(u,width(V&~t))
                    if h>=lo: L.append(h)
            M=max(L,default=0)
            if k==8:
                hi=min(hi,M)
                if hi<lo:return hi,True,calls
            else:
                newopts.append((M,v))
        # Given size x, a seven-face with M<x must be shattered.
        # Delta upper is increasing between successive M+1 breakpoints.
        ub=max((10*(x-8008)-3*sum(v for M,v in newopts if M<x)
                for x in {hi,*[M for M,v in newopts]} if lo<=x<=hi),
               default=0)
        return hi,ub<=0,calls
    # Examine endpoint cases in reproducibly shuffled order within range.
    # This first pass is budgeted; only exhausted ranges are exclusions.
    rng=np.random.default_rng(20261202)
    deadline=start+245
    processed=cleared=calls=0
    for a,b,C in sorted(ranges,key=lambda v:len(v[2])):
        keys=list(C); rng.shuffle(keys)
        stats=Counter(); rem=[]
        for i,j in keys:
            if monotonic()>deadline: break
            cap,dead,c=check(C[i,j],(1<<i)|(1<<j))
            stats['done']+=1; stats['excluded']+=int(dead)
            stats['width calls']+=c
            if not dead and len(rem)<3: rem.append((hex(reps[i]),hex(reps[j]),cap))
        processed+=stats['done']; cleared+=stats['excluded']; calls+=stats['width calls']
        print('ranks',a,b,'total',len(keys),dict(stats),'sample unresolved',rem,flush=True)
        if monotonic()>deadline:break
    print('totals',processed,cleared,calls,'flow cache',width.cache_info(),
          'seconds',round(monotonic()-start,2),flush=True)
run()
```
