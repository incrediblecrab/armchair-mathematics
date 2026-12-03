```python
from itertools import product
from functools import lru_cache
from collections import Counter
import math, random, time
import numpy as np

start = time.monotonic()
# x in Z/28 has clique x mod 4 and residue x mod 7. A cross difference
# +/-d has its own trit, not required to agree across the three clique offsets.
D = [d for d in range(1,15) if d%4]
N = 1 << len(D)
units = [a for a in range(1,28) if math.gcd(a,28)==1 and a<14]
def dist(x):
    return min(x%28,(-x)%28)
images = [[D.index(dist(a*d)) for d in D] for a in units]
perm = [[sum(1<<p[j] for j in range(len(D)) if m>>j&1) for m in range(N)]
        for p in images]
def offsets(m):
    return sorted({x%28 for j,d in enumerate(D) if m>>j&1 for x in (d,-d)})
off = [offsets(m) for m in range(N)]
conn = [any(d%2 for d in a) for a in off]  # intra-clique steps include 4
res = [tuple(sum(1<<(d%7) for d in ds if d%4==j) for j in range(4)) for ds in off]
rot = [[((v<<a)|(v>>(7-a)))&127 for a in range(7)] for v in range(128)]

def quick(M,A):
    # Three cops start in distinct cliques; robber must start in R=0.
    # The cop in F switches to R, the others cover N(r) intersect F.
    for f in (1,2,3):
        if not res[M][f]: continue
        u,v = [j for j in (1,2,3) if j!=f]
        b,c = (f-u)%4,(f-v)%4
        for am,mm in zip(rot[res[A][b]],rot[res[M][b]]):
            req_a,req_m = res[A][f]&~am,res[M][f]&~mm
            if any(not (req_a&~av or req_m&~mv)
                   for av,mv in zip(rot[res[A][c]],rot[res[M][c]])):
                return True
    return False

@lru_cache(None)
def parts(s):
    def canon(x):
        d={}
        return tuple(d.setdefault(v,len(d)) for v in x)
    return sorted({canon(x) for x in product(range(min(s,4)),repeat=4)})
@lru_cache(None)
def any_sheet(s,h):
    groups={}
    for i,x in enumerate(parts(s)):
        names={}
        key=tuple(names.setdefault(v,len(names)) for j,v in enumerate(x) if h!=j)
        groups[key]=groups.get(key,0)|(1<<i)
    nums=np.arange(1<<len(parts(s)),dtype=np.uint32)
    lookup=np.zeros(len(nums),dtype=np.uint16)
    for m in groups.values(): lookup[(nums&m)!=0] |= m
    return lookup
@lru_cache(None)
def term(s):
    T=np.zeros((28,28,28),dtype=np.uint16)
    for h in range(3):
        ix=[slice(None)]*3
        ix[h]=0
        T[tuple(ix)] |= sum(1<<i for i,x in enumerate(parts(s)) if x[h]==x[3])
    return T
def win(M,A,s):
    T=term(s)
    full=np.uint16((1<<len(parts(s)))-1)
    def pre(X,h):
        Y=any_sheet(s,h)[X]
        out=Y.copy()
        for source,ds in ((Y, list(range(4,28,4))+off[A]),(X,off[M^A])):
            for d in ds:
                if h==3: out |= np.roll(source,(d,d,d),axis=(0,1,2))
                else: out |= np.roll(source,d,axis=h)
        return out
    W=T
    while True:
        B=T|(full^pre(full^W,3))
        V=pre(pre(pre(B,2),1),0)
        if np.all(V==full): return True
        if np.array_equal(V,W): return False
        assert np.all((V&W)==W)
        W=V

@lru_cache(None)
def pathdata(s):
    n=28*s
    allv=(1<<n)-1
    low=sum(1<<(x*s) for x in range(28))
    names=[low*((1<<min(s,i+2))-1) for i in range(s)]
    return n,allv,names
def path(M,A,s,witness=False):
    n,allv,names=pathdata(s)
    full=sum(1<<(x*s) for x in list(range(0,28,4))+off[A])*((1<<s)-1)
    eq=sum(1<<(x*s) for x in off[M^A])
    adj=[]
    for x in range(28):
        k=x*s
        for t in range(s):
            m=full|(eq<<t)
            adj.append(((m<<k)&allv)|(m>>(n-k)))  # closed neighborhoods
    def dfs(u,avail,k,tm):
        opts=avail&adj[u]&names[tm]
        if k==5:
            return ((opts&-opts).bit_length()-1,) if opts else None
        avail &= ~adj[u]
        while opts:
            b=opts&-opts
            opts^=b
            v=b.bit_length()-1
            q=dfs(v,avail,k+1,max(tm,v%s))
            if q is not None: return (v,)+q
        return None
    q=dfs(0,allv^1,1,0)
    if q is None: return None if witness else False
    q=(0,)+q
    assert len(set(q))==6 and all(bool(adj[u]&(1<<v))==(j==i+1)
               for i,u in enumerate(q) for j,v in enumerate(q) if i<j)
    return tuple((u//s%4,u//s%7,u%s) for u in q) if witness else True

# First exhaust all tables with a path-free one-sheet retract, where
# g<p could occur. Then process tables already having a one-sheet P6.
reps=[m for m in range(1,N) if conn[m] and m==min(p[m] for p in perm)]
p1={m:path(m,m,1) for m in reps}
tables=[[],[]]
for m in reps:
    stabilizer=[p for p in perm if p[m]==m]
    a=m
    while True:
        if all(a<=p[a] for p in stabilizer):
            weight=len({(p[m],p[a]) for p in perm})
            tables[int(p1[m])].append((m,a,weight))
        if not a: break
        a=(a-1)&m
print("distance order",D,"connected orbit counts and multiplicities",
      [(len(t),sum(w for _,_,w in t)) for t in tables],flush=True)

rng=random.Random(61903)
for t in tables: rng.shuffle(t)
bgame={}
def gval(m,a):
    if quick(m,a): return 99,"two-move"
    for s in (5,):
        if win(m,a,s): return 99,"game"
    if m not in bgame: bgame[m]=win(m,m,1)
    if not bgame[m]: return 1,"game"
    lo,hi=2,5
    while lo<hi:
        mid=(lo+hi)//2
        if win(m,a,mid): lo=mid+1
        else: hi=mid
    return lo,"game"

for stage,t in enumerate(tables):
    H=Counter(); weighted=Counter(); how=Counter(); seen=set()
    for i,(m,a,w) in enumerate(t):
        if time.monotonic()-start>257: break
        g,method=gval(m,a)
        if p1[m]: p=1
        elif a==m: p=99
        else: p=next((s for s in range(2,7) if path(m,a,s)),99)
        H[g,p]+=1; weighted[g,p]+=w; how[method]+=1
        if g!=99 and (g,p) not in seen:
            print("finite example",m,a,g,p,"P6",path(m,a,p,True) if p!=99 else None,flush=True)
            seen.add((g,p))
        if g<p:
            print("CANDIDATE M,A,s",m,a,g,"win?",win(m,a,g),"path?",path(m,a,g),flush=True)
            raise SystemExit
        if (i+1)%5000==0:
            print("stage",stage,"done",i+1,"s",round(time.monotonic()-start,1),flush=True)
    print("stage",stage,"completed",sum(H.values()),"/",len(t),"orbit hist",sorted(H.items()),
          "labelled-table hist",sorted(weighted.items()),"certificates",how,
          "seconds",round(time.monotonic()-start,2),flush=True)
```
