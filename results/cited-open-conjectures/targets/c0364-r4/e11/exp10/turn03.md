```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
def pack(l,m,v):
    return int.from_bytes(bytes((*l,*m,*v)), "little")
def parts(b):
    t = tuple(b.to_bytes(24,"little"))
    return t[:8],t[8:16],t[16:]
def parity(b):
    return sum((x&1)<<i for i,x in enumerate(b.to_bytes(24,"little")))
unit = [[1<<(8*(8*r+k)) for k in range(8)] for r in range(8)]

# Additive LR-triangle coordinates, with lambda supplied by the boundary.
@lru_cache(maxsize=24000)
def hives(b):
    l,m,v = parts(b)
    assert sum(l)+sum(m)==sum(v) and max(v)<128
    if any(x>y for x,y in zip(l,v)):
        return ()
    cells = [(r,c) for r in range(8) for c in range(v[r]-1,l[r]-1,-1)]
    idx = {rc:i for i,rc in enumerate(cells)}
    height = sum(x>0 for x in m)
    steps = [(r,idx.get((r-1,c),-1),idx.get((r,c+1),-1),
              min(r,height-1-sum(v[s]>c for s in range(r+1,8))))
             for r,c in cells]
    labels = [0]*len(cells)
    used = [0]*8
    out = []
    def visit(i,h):
        if i==len(cells):
            out.append(h)
            return
        r,a,t,hi = steps[i]
        lo = labels[a]+1 if a>=0 else 0
        if t>=0:
            hi=min(hi,labels[t])
        for k in range(lo,hi+1):
            if used[k]==m[k] or (k and used[k]>=used[k-1]):
                continue
            used[k]+=1
            labels[i]=k
            visit(i+1,h+unit[r][k])
            used[k]-=1
    visit(0,0)
    return tuple(out)

def col(p):
    return tuple(int(i<p) for i in range(8))
def dual(x):
    return tuple(x[0]-a for a in reversed(x))

G=[]
seen=set()
def add(l,m,v):
    b=pack(l,m,v)
    if b and b not in seen:
        H=hives(b)
        assert len(H)==1,(parts(b),len(H))
        seen.add(b)
        G.append((b,H[0]))
def orbit(l,m,v):
    W=(tuple(x-l[-1] for x in l),tuple(x-m[-1] for x in m),dual(v))
    for T in (W,tuple(map(dual,W))):
        for a,b,w in permutations(T):
            z=dual(w)
            t,rem=divmod(sum(a)+sum(b)-sum(z),8)
            assert rem==0 and t>=0
            add(a,b,tuple(x+t for x in z))

for p,q in product(range(9),repeat=2):
    for j in range(max(0,p+q-8),min(p,q)+1):
        add(col(p),col(q),tuple(x+y for x,y in zip(col(j),col(p+q-j))))
n0=len(G)
assert n0==164
for b,h in G[:]:
    orbit(*parts(b))
n1=len(G)
for delta in product(range(2),repeat=8):
    if not any(delta):
        continue
    l=[0]*8
    for r in reversed(range(7)):
        l[r]=l[r+1]+max(0,delta[r+1]-delta[r])
    orbit(tuple(l),col(sum(delta)),tuple(x+y for x,y in zip(l,delta)))
n=len(G)
print("independently verified unique generators, Pieri / Pieri orbit / minimal strip orbit:",
      n0,n1,n,flush=True)

P=[parity(b) for b,h in G]
assert all(P)
bits=(n-1).bit_length()
mask=(1<<bits)-1
shift=2*bits
assert 24+shift<63
R=np.fromiter((((p^P[j])<<shift)|(i<<bits)|j
               for i,p in enumerate(P) for j in range(i+1,n)),
              dtype=np.int64,count=n*(n-1)//2)
R.sort()

def circuits(k):
    if k==2:
        for i in range(n0,n):
            yield i,i
        for x in R[:R.searchsorted(1<<shift)]:
            v=int(x)
            if (v&mask)>=n0:
                yield (v>>bits)&mask,v&mask
        return
    L=((np.array(P,dtype=np.int64)<<shift)|np.arange(n,dtype=np.int64)) if k==3 else R
    key=(L>>shift)<<shift
    lo=R.searchsorted(key+(((L&mask)+1)<<bits))
    hi=R.searchsorted(key+(1<<shift))
    for t in np.flatnonzero(lo<hi):
        u=int(L[t])
        left=(u&mask,) if k==3 else ((u>>bits)&mask,u&mask)
        for x in R[lo[t]:hi[t]]:
            v=int(x)
            j=v&mask
            if j<n0:
                continue
            ids=left+((v>>bits)&mask,j)
            # With all masks nonzero, a nonminimal zero-sum triple
            # or quadruple must contain a pair of equal masks.
            if len({P[i] for i in ids})==k:
                yield ids

D={}
for k in (2,3,4):
    hist=Counter()
    bad=Counter()
    tests=Counter()
    spreads=Counter()
    distinct=set()
    best=None
    complete=True
    for cnt,ids in enumerate(circuits(k),1):
        S=sum(G[i][0] for i in ids)
        assert not parity(S)
        b=S>>1
        H=hives(b)
        c=len(H)
        assert c
        Z=sum(G[i][1] for i in ids)
        hist[c]+=1
        Hset=H if c<12 else set(H)
        split=any(Z-a in Hset for a in H)
        if not split:
            bad[c]+=1
            if best is None or c<best[0]:
                best=(c,parts(b),[parts(G[i][0]) for i in ids])
        if c==3:
            pair={a+d for a,d in combinations_with_replacement(H,2)}
            if b not in D:
                HH=hives(S)
                assert pair.issubset(HH)
                D[b]=HH
            HH=D[b]
            assert Z in HH
            tests[len(pair),len(HH),split]+=1
            distinct.add(b)
            s=sorted(t[0]-t[-1] for t in parts(b))
            if s[0]>=3 and s[-1]>=6:
                spreads[len(pair),len(HH)]+=1
            if len(HH)>6:
                print("COUNTEREXAMPLE:",parts(b),"generator boundaries",[parts(G[i][0]) for i in ids],
                      "H(1),H(2)",c,len(HH),"base arrays",H,"outside arrays",sorted(set(HH)-pair),
                      flush=True)
                raise SystemExit
        if cnt%512==0 and monotonic()-start>245:
            complete=False
            break
    print("length",k,"complete",complete,"new circuits",sum(hist.values()),
          "base counts",sorted(hist.items()),"nonsplits",sorted(bad.items()),
          "base-three (pair count,H2,Z splits)",sorted(tests.items()),
          "distinct base-three boundaries",len(distinct),
          "base-three passing spread screen",sorted(spreads.items()),
          "smallest nonsplit",best,"elapsed",round(monotonic()-start,1),flush=True)
    if not complete:
        break
print("distinct base-three boundaries over this run, by H2:",sorted(Counter(map(len,D.values())).items()))
```
