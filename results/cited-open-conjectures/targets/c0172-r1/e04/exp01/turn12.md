```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

# Go one layer deeper: the interior core is a wheel. Its hub has color 3;
# successive core-cycle colors u,v are distinct in {0,1,2}. Across each
# core edge uv is a rim vertex z, colored either 3 or the third non-hub
# color. This makes BOTH triangles incident with uv rainbow, independently
# of their marking bits. Ignore their centers' contributions altogether.
# A failure of this stronger coloring strategy is not a counterexample.
start = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def bm(cs): return sum(1<<c for c in set(cs))

@lru_cache(None)
def fan(word,h,a,b):
    rows = set()
    for mid in product(C,repeat=len(word)-1):
        cs = (a,)+mid+(b,)
        seen = [1<<h]*len(cs)
        H = bm(cs)
        for i,t in enumerate(word):
            u,v = cs[i:i+2]
            seen[i] |= 1<<v
            seen[i+1] |= 1<<u
            if t=="1":
                if len({h,u,v})!=3: break
                H = seen[i] = seen[i+1] = 15
        else:
            if all(cap[x]==15 for x in seen[1:-1]):
                rows.add((cap[H],cap[seen[0]],cap[seen[-1]]))
    return rows

# First check the one-interior-vertex case using two fan sectors of length
# >=2. This tests rim wheels of every size and every subset of marked faces.
basis = ("00","000","0000")
fail = []
for w,v in product(basis,repeat=2):
    if not any(all(cap[x|y]==15 for x,y in zip(p,(q[0],q[2],q[1])))
               for a,b in product(C,repeat=2)
               for p in fan(w,3,a,b) for q in fan(v,3,b,a)):
        fail.append((w,v))
print("one-interior-vertex wheel: sector-pair closures",9,"failures",fail)

# State (u,v,z,rich): does the past supply a color outside {u,v} at z?
# At a nonempty sector we forget z, requiring its demand to be met.
# At an empty sector z is the SAME vertex on both sides: accumulate its
# colors instead. A turn u!=w at least once ensures the central hub sees 3.
states = [(u,v,z,e) for u,v,other in permutations(range(3))
          for z in (other,3) for e in range(2)]
ix = {s:i for i,s in enumerate(states)}
initial = [i for i,(u,v,z,e) in enumerate(states) if (u,v)==(0,1)]
symbols = ("0","1",*basis,"-")
def trans(word):
    plain,turn = [0]*24,[0]*24
    for i,(u,v,z,e) in enumerate(states):
        for w in set(range(3))-{v}:
            for Z in (3,3-v-w):
                if word=="-":
                    if z!=Z or len({3,u,w,z})<3: continue
                    out = {bool(e or u!=w)}
                else:
                    out = {bool(B & ~bm((v,w))) for H,A,B in fan(word,v,z,Z)
                           if cap[H|bm((3,u,w,z,Z))]==15 and (e or A & ~bm((u,v)))}
                for f in out:
                    j = ix[v,w,Z,int(f)]
                    plain[i] |= 1<<j
                    if u!=w: turn[i] |= 1<<j
    return tuple(plain),tuple(turn)

mats = [trans(s) for s in symbols]
def spread(m,T):
    out = 0
    while m:
        b = m & -m
        out |= T[b.bit_length()-1]
        m ^= b
    return out

@lru_cache(None)
def step(row,j):
    plain,turn = mats[j]
    return spread(row[0],plain),spread(row[0],turn)|spread(row[1],plain)

I = tuple((1<<i,0) for i in initial)
def extend(R,j): return tuple(step(row,j) for row in R)
def closed(R): return any(t>>i&1 for i,(m,t) in zip(initial,R))

# Exact reachability on the finite relation semigroup. Store one shortest
# word per matrix and length category. First test all-positive fan lengths;
# then allow absent sectors, requiring at least four nonempty sectors so the
# rim vertices are distinct where needed. Neither run samples center masks.
def search(symbol_ids,minimum_nonempty):
    layer = {(I,0):()}
    visited = set()
    gaps = []
    for length in range(1,100):
        new = {}
        for (R,d),prefix in layer.items():
            for j in symbol_ids:
                S = extend(R,j)
                f = min(minimum_nonempty,d+(symbols[j]!="-"))
                key = (S,f)
                if key not in new and (length<=4 or key not in visited):
                    new[key] = prefix+(j,)
        if length>=4:
            for (S,f),w in new.items():
                if f==minimum_nonempty and not closed(S):
                    gaps.append(tuple(symbols[j] for j in w))
                    if len(gaps)==4: break
            visited.update(new)
        if length<=6 or not new or gaps:
            print("alphabet",len(symbol_ids),"length",length,"new states",len(new),
                  "visited after startup",len(visited),"failed words",gaps,flush=True)
        if gaps or not new: return len(visited),gaps,not new
        if monotonic()-start>235:
            print("partial reachability only",flush=True)
            return len(visited),gaps,False
        layer = new
    return len(visited),gaps,False

print("positive-sector result",search(range(5),0))
print("allowing null sectors result",search(range(6),4))
orders = [(1,16,3,0),(2,96,6,0),(4,704,11,1),(13,8832,26,8),
          (41,107776,65,27),(162,1654272,278,103),(698,27937792,1063,505),
          (3328,521988096,4692,2620),(16776,10340175872,22525,14001),
          (88384,214550863872,113246,76530),(479023,4587173691392,584889,428674)]
print("orders 6..16 combined: disks, masks, verified intervals, one-interval disks",
      tuple(map(sum,zip(*orders))))
print("seconds",round(monotonic()-start,2))
```
