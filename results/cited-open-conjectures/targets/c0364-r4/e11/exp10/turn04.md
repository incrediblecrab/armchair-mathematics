```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start=monotonic()
N=8
def pack(l,m,v):
    return int.from_bytes(bytes((*l,*m,*v)),"little")
def parts(b):
    t=tuple(b.to_bytes(24,"little"))
    return t[:8],t[8:16],t[16:]
def par(b):
    return sum((x&1)<<i for i,x in enumerate(b.to_bytes(24,"little")))
U=[[1<<(8*(8*r+k)) for k in range(8)] for r in range(8)]
def col(p):
    return tuple(int(i<p) for i in range(8))

@lru_cache(maxsize=18000)
def tableaux(b,limit):
    l,m,v=parts(b)
    assert sum(l)+sum(m)==sum(v) and all(l[i]<=v[i] for i in range(8))
    cells=[(r,c) for r in range(8) for c in range(v[r]-1,l[r]-1,-1)]
    idx={rc:i for i,rc in enumerate(cells)}
    height=sum(x>0 for x in m)
    steps=[(r,idx.get((r-1,c),-1),idx.get((r,c+1),-1),
            min(r,height-1-sum(v[s]>c for s in range(r+1,8))))
           for r,c in cells]
    labels=[0]*len(cells)
    used=[0]*8
    out=[]
    def visit(i,h):
        if i==len(cells):
            out.append(h)
            return
        r,a,t,hi=steps[i]
        lo=labels[a]+1 if a>=0 else 0
        if t>=0: hi=min(hi,labels[t])
        for k in range(lo,hi+1):
            if used[k]==m[k] or (k and used[k]>=used[k-1]): continue
            used[k]+=1
            labels[i]=k
            visit(i+1,h+U[r][k])
            used[k]-=1
            if len(out)==limit: return
    visit(0,0)
    return tuple(out)

def minlam(h):
    rows=[list(h.to_bytes(64,"little")[8*r:8*r+8]) for r in range(8)]
    l=[0]*8
    for r in reversed(range(7)):
        up=down=gap=0
        for k in range(8):
            down+=rows[r+1][k]
            gap=max(gap,down-up)
            up+=rows[r][k]
        l[r]=l[r+1]+gap
    m=tuple(map(sum,zip(*rows)))
    v=tuple(l[r]+sum(rows[r]) for r in range(8))
    return pack(l,m,v)

# Enumerate the least possible lambda for every ballot row array of
# content-width two. Every such array is a sum of two column arrays
# before enforcing column strictness in the skew shape.
columns=[]
for mask in range(1,256):
    rows=[r for r in range(8) if mask>>r&1]
    h=sum(U[r][k] for k,r in enumerate(rows))
    b=minlam(h)
    columns.append((h,b,b&255))

min_split_width={}
for (x,b,w),(y,d,z) in combinations_with_replacement(columns,2):
    key=x+y
    min_split_width[key]=min(min_split_width.get(key,100),w+z)

def dual(x):
    return tuple(x[0]-t for t in reversed(x))
def orbit(b):
    l,m,v=parts(b)
    T=(tuple(t-l[-1] for t in l),tuple(t-m[-1] for t in m),dual(v))
    for Q in (T,tuple(map(dual,T))):
        for x,y,z in permutations(Q):
            v0=dual(z)
            d,rem=divmod(sum(x)+sum(y)-sum(v0),8)
            assert rem==0 and d>=0
            yield pack(x,y,tuple(t+d for t in v0))

old=set()
for p in range(9):
    for q in range(9):
        for j in range(max(0,p+q-8),min(p,q)+1):
            b=pack(col(p),col(q),tuple(x+y for x,y in zip(col(j),col(p+q-j))))
            if b: old.add(b)
for _,b,_ in columns:
    old.update(orbit(b))
for b in tuple(old): old.update(orbit(b))
old.discard(0)
assert len(old)==716,len(old)

seeds=set()
ordinary=0
for h,splitwidth in min_split_width.items():
    b=minlam(h)
    assert (b&255)<=splitwidth
    if (b&255)<splitwidth:
        ordinary+=1
        seeds.add(b)
G=set(old)
for b in seeds: G.update(orbit(b))
G.discard(0)
G=sorted(G)
print("width-two distinct row arrays / nondecomposable at minimum lambda / their boundaries:",
      len(min_split_width),ordinary,len(seeds),
      "; total boundary list after flag permutations and duality",len(G),flush=True)

# For the expansion take every ordinary integral hive over each
# selected boundary. This also covers non-additive flag symmetries.
A={}
for b in G:
    H=tableaux(b,10000)
    assert 0<len(H)<10000
    A[b]=H
print("ordinary hives",sum(map(len,A.values())),
      "boundary multiplicities",sorted(Counter(map(len,A.values())).items()),
      "elapsed",round(monotonic()-start,1),flush=True)
B=defaultdict(list)
for b in G: B[par(b)].append(b)
def spread(b):
    return tuple(t[0]-t[-1] for t in parts(b))
W={b:spread(b) for b in G}
print("signature groups",len(B),"largest group",max(map(len,B.values())),
      "zero-signature boundaries",len(B.get(0,[])),flush=True)

def process(k,bounds,screen):
    global best
    if all(b in old for b in bounds): return
    raw[k]+=1
    if screen:
        widths=tuple(map(sum,zip(*(W[b] for b in bounds))))
        if min(widths)<6 or max(widths)<12: return
    S=sum(bounds)
    assert not par(S)
    b=S>>1
    H=tableaux(b,5)
    c=len(H)
    assert c
    hist[k,c]+=1
    if c>=5: return
    if c==1 or c==2: return
    pairs={x+y for x,y in combinations_with_replacement(H,2)}
    isum={0}
    for d in bounds: isum={x+y for x in isum for y in A[d]}
    outside=isum-pairs
    if outside:
        bad[k,c]+=1
        if c<best:
            best=c
            print("nonsplitting sum, base count",c,"base",parts(b),
                  "ordinary boundaries",[parts(d) for d in bounds],
                  "one nonsplit array",min(outside),flush=True)
    if c==3:
        D=tableaux(S,7)
        assert pairs.issubset(D) or len(D)==7
        three[k,len(pairs),len(D)]+=1
        if len(D)>=7:
            print("COUNTEREXAMPLE: lambda,mu,nu =",parts(b),"base arrays",H,
                  "seven doubled arrays",D,"ordinary boundaries",[parts(d) for d in bounds],
                  "encoding digit (8*r+k) in radix 256 counts letter k+1 in row r+1",
                  flush=True)
            raise SystemExit
        assert isum.issubset(D)
        distinct.add(b)

raw=Counter();hist=Counter();bad=Counter();three=Counter();distinct=set();best=5
def show(k,complete):
    print("length",k,"complete",complete,"new boundary combinations",raw[k],
          "base counts (5 is >=5)",sorted((c,v) for (a,c),v in hist.items() if a==k),
          "base-three (pair count,H2)",sorted(((p,d),v) for (a,p,d),v in three.items() if a==k),
          "nonsplits among base 3 or 4",sorted((c,v) for (a,c),v in bad.items() if a==k),
          "cumulative distinct base-three",len(distinct),"elapsed",round(monotonic()-start,1),flush=True)

for b in B.get(0,[]): process(1,(b,),False)
show(1,True)
# Two ordinary hives over the SAME boundary always split; only
# distinct boundaries can provide a length-two witness.
for p,group in B.items():
    if p:
        for x,y in combinations(group,2): process(2,(x,y),False)
show(2,True)

# Length three, targeting just the spread region not already excluded
# in the research log. Vectorized XOR join, strict signature order.
keys=np.array(sorted(p for p in B if p),dtype=np.int32)
present=np.zeros(1<<24,dtype=np.bool_)
present[keys]=True
complete=True
for i,u in enumerate(keys):
    if monotonic()-start>248:
        complete=False
        break
    vs=keys[i+1:]
    ws=vs^u
    for j in np.flatnonzero((vs<ws)&present[ws]):
        for a in B[int(u)]:
            for d in B[int(vs[j])]:
                for f in B[int(ws[j])]:
                    process(3,(a,d,f),True)
show(3,complete)
print("length-three signature shards processed",len(keys) if complete else i,"of",len(keys))
```
