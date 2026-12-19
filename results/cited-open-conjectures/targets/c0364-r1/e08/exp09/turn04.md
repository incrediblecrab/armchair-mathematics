```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import accumulate, combinations, combinations_with_replacement
from operator import add, or_
import time
import numpy as np

start=time.monotonic()
def elapsed():
    return round(time.monotonic()-start,1)
def plus(a,b):
    return bytes(map(add,a,b))
def arr(b):
    return np.frombuffer(b,dtype=np.uint8).astype(np.int16)
def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def indices(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

@lru_cache(maxsize=60000)
def rowopts(u,d):
    r=len(u)
    t=d-u[-1]
    if not 0<=t<=u[0]-u[-1]:
        return ()
    out=[]
    x=[0]*r
    x[-1]=u[-1]
    def gen(j,left):
        if j==r-1:
            if not left:
                out.append((tuple(u[k]-x[k] for k in range(r-1)),
                            bytes(x),tuple(accumulate(x))))
            return
        for a in range(max(0,left-u[j+1]+u[-1]),min(left,u[j]-u[j+1])+1):
            x[j]=a
            gen(j+1,left-a)
    gen(0,t)
    return tuple(out)

def lr(l,m,n,cap,points=False):
    d=tuple(b-a for a,b in zip(l,n))
    if min(d)<0 or sum(d)!=sum(m):
        return [] if points else 0
    pref=tuple(accumulate(d))
    rows=[None]*len(d)
    out=[]
    def visit(i,u,below):
        if i<0:
            if points:
                out.append(b''.join(rows))
            return 1
        g=l[i]-l[i+1] if below else 0
        if below and below[0]>g:
            return 0
        s=0
        for j in range(i):
            s+=u[j]
            if s<pref[j]:
                return 0
        need=tuple(below[k+1]-g for k in range(i)) if below else ()
        count=0
        for prev,w,c in rowopts(u,d[i]):
            if any(c[k]<y for k,y in enumerate(need)):
                continue
            rows[i]=w
            count+=rec(i-1,prev,c)
            if (len(out) if points else count)>=cap:
                return cap
        return count
    rec=visit if points else lru_cache(None)(visit)
    val=rec(len(d)-1,tuple(m),())
    if not points:
        rec.cache_clear()
    return out if points else val

def fb(b,cap,points=False):
    return lr(b[:8],b[8:16],b[16:],cap,points)
@lru_cache(maxsize=400000)
def f4(b):
    return fb(b,4)
def deficits(b):
    return tuple(accumulate(b[i]+b[8+i]-b[16+i] for i in range(7)))
def walls(b):
    return sum((b[j+i]>b[j+i+1])<<(7*k+i)
               for k,j in enumerate((0,8,16)) for i in range(7))
C=[sum(not(m&((1<<j)-(1<<i))) for i in range(8) for j in range(i+1,8))
   for m in range(128)]
@lru_cache(maxsize=80000)
def wallpass(w):
    c=[C[(w>>i)&127] for i in (0,7,14)]
    return max(c)<=9 and sum(c)<=13

R=sorted({bytes([int(i<a) for i in range(8)]+[int(i<b) for i in range(8)]
                +[int(i<k)+int(i<a+b-k) for i in range(8)])
          for a in range(8) for b in range(8) if a+b
          for k in range(max(0,a+b-8),min(a,b)+1)})
Z=[b for b in R if deficits(b)[1]==0]
O=[b for b in R if deficits(b)[1]==1]
groups=defaultdict(list)
for b in sorted({plus(x,y) for x in Z for y in O}):
    pts=fb(b,3,True)
    if len(pts)==2:
        p,q=sorted(pts)
        v=bytes(y-x+64 for x,y in zip(p,q))
        assert np.gcd.reduce(np.abs(arr(v)-64))==1
        groups[v].append(b)
roots={}
pairs=0
for v,g in groups.items():
    for a,b in combinations_with_replacement(g,2):
        pairs+=1
        roots.setdefault(plus(a,b),(a,b,v))
base=Counter()
Q=[]
for B in sorted(roots):
    c=f4(B)
    assert c>=3
    base[c]+=1
    if c==3:
        Q.append(B)
print("zero-deficit2 rays",len(Z),"one-deficit2 rays",len(O),
      "exact-two roots",sum(map(len,groups.values())),"directions",len(groups),
      "all matched seed pairs",pairs,"distinct seed sums",len(roots),
      "seed sum counts (4=capped)",dict(base),"seconds",elapsed(),flush=True)

normals=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    P={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    by=defaultdict(list)
    for s in S:
        by[sum(P[s])].append(s)
    for i in S:
        for j in S:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k],2)==1:
                    h=np.zeros(24,dtype=np.int16)
                    h[list(i)]=1
                    h[[8+t for t in j]]=1
                    h[[16+t for t in k]]=-1
                    normals.append(h)
T=np.array(normals)
assert len(T)==8499
TZ=T@np.stack([arr(b) for b in Z]).T
assert TZ.min()>=0
# Group facets by the set of allowable ray types which can raise them.
by_support=defaultdict(list)
for i,row in enumerate(TZ):
    by_support[bits(row>0)].append(i)
supports=[]
for s,ii in by_support.items():
    mark=np.zeros(len(T),dtype=np.bool_)
    mark[ii]=1
    supports.append((s,bits(mark)))
supports.sort(key=lambda t:t[0].bit_count())
ALL=(1<<len(Z))-1
ZW=[walls(b) for b in Z]
ZD=[deficits(b) for b in Z]
improves_deficit=sum(1<<j for j,d in enumerate(ZD) if max(d)>0)
F=Counter()
maxdepth=0
class EndRun(Exception):
    pass
class Candidate(Exception):
    pass
def search(b,possible,path):
    global maxdepth
    if elapsed()>264:
        raise EndRun
    F["nodes"]+=1
    maxdepth=max(maxdepth,len(path))
    t=T@arr(b)
    assert t.min()>=0 and deficits(b)[1]==2
    deficient=bits(t<2)
    w=walls(b)
    d=deficits(b)
    if not deficient and wallpass(w) and max(d)>=4:
        print("RESIDUAL BASE THREE",list(b),"seed summands",[list(x) for x in roots[root][:2]],
              "added zero rays",[list(Z[j]) for j in path],"base row arrays",
              [p.hex() for p in fb(b,4,True)],"doubled cap7",
              [p.hex() for p in fb(plus(b,b),7,True)],flush=True)
        raise Candidate
    # If b+r already has four tableaux, adding any further rays cannot
    # bring the count back to three (translation by a feasible hive).
    allowed=0
    for j in indices(possible):
        if f4(plus(b,Z[j]))==3:
            allowed|=1<<j
    if not allowed:
        F["no allowed ray"]+=1
        return
    fullw=reduce(or_,(ZW[j] for j in indices(allowed)),w)
    if not wallpass(fullw):
        F["unreachable walls"]+=1
        return
    if max(d)<4 and not (allowed&improves_deficit):
        F["unreachable deficits"]+=1
        return
    best=None
    for s,facets in supports:
        if facets&deficient:
            mask=s&allowed
            n=mask.bit_count()
            if n==0:
                F["unreachable Horn margin"]+=1
                return
            if best is None or n<best[0]:
                best=(n,mask)
    if not wallpass(w):
        mask=sum(1<<j for j in indices(allowed) if ZW[j]&~w)
        if best is None or mask.bit_count()<best[0]:
            best=(mask.bit_count(),mask)
    if max(d)<4:
        mask=allowed&improves_deficit
        if best is None or mask.bit_count()<best[0]:
            best=(mask.bit_count(),mask)
    assert best is not None and best[0]>0
    # A completion uses at least one ray from this obligation. Branch on
    # the least such ray used, allowing it again. Four copies per type
    # suffice: clipping higher multiplicities to four preserves all the
    # target threshold tests, and cannot increase the LR count.
    live=allowed
    for j in indices(best[1]):
        down=live if path.count(j)<3 else live&~(1<<j)
        search(plus(b,Z[j]),down,path+(j,))
        live&=~(1<<j)

finished=0
try:
    for root in Q:
        search(root,ALL,())
        finished+=1
except EndRun:
    print("time budget at root",finished,flush=True)
except Candidate:
    print("candidate path requires checking whether extensions split into two exact-two summands",
          flush=True)
print("fully resolved exact-three seed sums",finished,"of",len(Q),
      "search nodes and leaf reasons",dict(F),"max added depth",maxdepth,
      "count cache",f4.cache_info(),"seconds",elapsed(),flush=True)
```
