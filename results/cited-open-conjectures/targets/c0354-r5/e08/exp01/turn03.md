```python
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
M = 2046
def low(k): return (1 << k) - 1
def pack(a): return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

P = np.array([[(w & low(k)).bit_count() for k in range(11)] for w in range(1024)], dtype=np.int16)
D = np.zeros((1024,1024), dtype=np.int16)
for k in range(1,11):
    np.maximum(D, P[:,k,None] + P[:,k] - k, out=D)
T = [(u,w,c) for u in range(3) for w in range(1024) for c in range(3)
     if D[w,w] >= max(2*u,2*c+2*w.bit_count()-10)]
def graph(T):
    U,W,C = np.array(T,dtype=np.int16).T
    b = [pack(D[w,W] < np.maximum(u+U,c+C+w.bit_count()+P[W,10]-10)) for u,w,c in T]
    wt = [(1+(u==1))*(1+(c==1)) for u,w,c in T]
    layers = [pack(np.array(wt)==a) for a in (1,2,4)]
    def mass(S):
        return (S&layers[0]).bit_count()+2*(S&layers[1]).bit_count()+4*(S&layers[2]).bit_count()
    return b,wt,mass
bad,wt,mass = graph(T)
T = [T[j] for j in sorted(range(len(T)),key=lambda j:(mass(bad[j]),-wt[j],j))]
bad,wt,mass = graph(T)
N = len(T)
ALL = low(N)
ix = {t:j for j,t in enumerate(T)}
assert N==2990 and mass(ALL)==4944
assert all(not ((b>>j)&1) for j,b in enumerate(bad))

def typ(x): return 2-(x&3).bit_count(), (x>>2)&1023, (x>>12).bit_count()
def outside(x,i):
    a = 2+2*i
    k = (x&low(a)).bit_count()
    return k<2+i or x.bit_count()-k>5-i
def gate(i,r):
    a = 2+2*i
    t = min(a,r,max(2+i,r-5+i)-1)
    if t<0 or r-t>14-a: return None
    return low(t) | (low(r-t)<<a)

escape,outs,gates = {},{},{}
prod = []
for i in range(6):
    prod.append(sum(not outside(x,i) for x in range(1<<14)))
    for r in range(2,13):
        def match(v):
            u,w,c=v
            k=2-u+(w&low(2*i)).bit_count()
            return 2-u+w.bit_count()+c==r and (k<2+i or r-k>5-i)
        outs[i,r] = sum(1<<j for j,t in enumerate(T) if match(t))
        x = gate(i,r)
        j = ix.get(typ(x)) if x is not None else None
        gates[i,r]=j
        if j is not None:
            assert outs[i,r] & (1<<j)
            escape[j]=sum(1<<h for h in range(6) if outside(x,h))
        else:
            assert outs[i,r]==0

leaves=[]
def split(S,E,path):
    if mass(S)<=M: return
    if E==63:
        leaves.append((path,S))
        return
    i=next(i for i in (2,3,1,4,0,5) if not E&(1<<i))
    for r in range(2,13):
        j=gates[i,r]
        if j is not None and S&(1<<j):
            split(S&~bad[j], E|escape[j], path+((i,r),))
        S &= ~outs[i,r]
    assert mass(S)<=prod[i]
split(ALL,0,())
assert len(leaves)==383

# Each charge buys a conflict clique. The loop intersects every selected
# vertex's conflict mask, so every pair charged together is incompatible.
def cover(S,look):
    rem=wt.copy()
    live=S
    cost=0
    while live:
        cand=live
        clique=[]
        while cand:
            b=cand&-cand
            v=b.bit_length()-1
            if look>1 and clique:
                tail=cand^b
                score=(bad[v]&cand).bit_count()
                for _ in range(look-1):
                    if not tail: break
                    b=tail&-tail
                    tail ^= b
                    j=b.bit_length()-1
                    s=(bad[j]&cand).bit_count()
                    if s>score: v,score=j,s
            clique.append(v)
            cand &= bad[v]
        charge=min(rem[j] for j in clique)
        cost+=charge
        for j in clique:
            rem[j]-=charge
            if not rem[j]: live ^= 1<<j
    return cost

rootcost={}
rootmode={}
for p,S in leaves:
    rootcost[p]=cover(S,1)
    rootmode[p]=1
    if rootcost[p]>M:
        c=cover(S,5)
        if c<rootcost[p]:
            rootcost[p],rootmode[p]=c,5
opens=[(p,S) for p,S in leaves if rootcost[p]>M]
print("products",prod,"root covers certified/open",383-len(opens),len(opens),
      "cost range",min(rootcost.values()),max(rootcost.values()),flush=True)
print("open bound histogram in tens",sorted(Counter(rootcost[p]//10 for p,S in opens).items()),flush=True)

# For each distinct conflict mask B find H={j : B subset bad[j]}.
# Every point of H conflicts with every point of B. Thus an independent
# set is in S\B or S\H, without assuming that any particular type is forced.
classes={}
for j,b in enumerate(bad): classes[b]=classes.get(b,0)|(1<<j)
cuts=[]
for b in classes:
    if b:
        h=0
        for c,group in classes.items():
            if b&c==b: h|=group
        assert not b&h
        cuts.append((b,h))
print("distinct conflict masks",len(classes),"setup seconds",round(monotonic()-start,2),flush=True)

stats=Counter()
proof=sha256()
open_after=[]
leaf_upper=[]
worst=[]
class Found(Exception): pass
def finish(S,depth,tally,isroot=False):
    tally[0]+=1
    stats["visited"]+=1
    raw=mass(S)
    if raw<=M:
        stats["raw"]+=1
        proof.update(f"r{raw};".encode())
        return raw
    if not isroot:
        ub=cover(S,1)
        if ub>M: ub=min(ub,cover(S,5))
        if ub<=M:
            stats["cover"]+=1
            proof.update(f"c{ub};".encode())
            return ub
    if depth>=12 or tally[0]>=150 or monotonic()-start>235:
        return None
    best=(0,0)
    pick=None
    for i,(b,h) in enumerate(cuts):
        x=mass(S&b); y=mass(S&h)
        key=(min(x,y),max(x,y))
        if key>best and x and y:
            best,pick=key,i
    if pick is None:
        assert all(not bad[j]&S for j in bits(S))
        family=[x for x in range(1<<14) if (j:=ix.get(typ(x))) is not None and S&(1<<j)]
        assert len(family)==raw and all((x&y).bit_count()>=2 and (x|y).bit_count()<=12
                                       for i,x in enumerate(family) for y in family[:i+1])
        print("WITNESS",raw,[T[j] for j in bits(S)],flush=True)
        raise Found
    b,h=cuts[pick]
    proof.update(f"b{pick};".encode())
    a=finish(S&~b,depth+1,tally)
    if a is None: return None
    z=finish(S&~h,depth+1,tally)
    if z is None: return None
    return max(a,z)

try:
    for p,S in sorted(leaves,key=lambda t:(rootcost[t[0]],t[0])):
        proof.update(str(p).encode())
        if rootcost[p]<=M:
            proof.update(f"C{rootmode[p]}:{rootcost[p]};".encode())
            leaf_upper.append(rootcost[p])
            continue
        if monotonic()-start>235:
            open_after.append((p,rootcost[p],0))
            continue
        tally=[0]
        val=finish(S,0,tally,True)
        worst.append((tally[0],rootcost[p],p))
        if val is None: open_after.append((p,rootcost[p],tally[0]))
        else: leaf_upper.append(val)
    print("gate leaves certified/open",len(leaf_upper),len(open_after),"residual nodes",dict(stats))
    print("verified upper bound range", (min(leaf_upper),max(leaf_upper)) if leaf_upper else None)
    print("hardest visited",sorted(worst,reverse=True)[:6])
    print("open sample",open_after[:12],"transcript sha256",proof.hexdigest())
except Found:
    pass
print("seconds",round(monotonic()-start,2))
```
