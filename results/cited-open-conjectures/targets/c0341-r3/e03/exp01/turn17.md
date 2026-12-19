```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, deque, Counter
from time import monotonic

# Test the previous three-port invariant on bipyramids of UNBOUNDED
# circumference. Cut the ring at one edge, leaving a strip with ports
# (top pole, bottom pole, left ring vertex, right ring vertex). Grow the
# strip by one sector and close it by restoring the missing ring edge.
start=monotonic()
limit=start+268
P=tuple(sum(1<<j for j in c) for c in combinations(range(5),2))
palette=[{a:sum(1<<p[j] for j in range(5) if a>>j&1) for a in P}
         for p in permutations(range(5))]
def orbits(n):
    reps=[]; index={}
    for t in product(P,repeat=n):
        if t not in index:
            j=len(reps); reps.append(t)
            for p in palette: index[tuple(p[a] for a in t)]=j
    return reps,index
r3,i3=orbits(3); r4,i4=orbits(4)
inv=dict(zip([t for t in product((1,2,3),repeat=3) if sum(t) not in (3,5)],
             [24576,5120,7168,26624,22528,516,772,91,234,644,
              370,422,24832,17152,5248,2168,3240,4736,10544,23520]))
def face(a,b,c,x,y,z):
    return bool(inv.get((x,y,z),0)>>i3[a,b,c]&1)
def sector(a,b,c,d,e,t):
    T,B,L,R=t
    return face(T,L,R,a,c,e) and face(B,L,R,b,d,e)
@lru_cache(None)
def one(a,b,c,d,e):
    return sum(1<<j for j,t in enumerate(r4) if sector(a,b,c,d,e,t))
@lru_cache(None)
def images(a,b,c,d,e):
    return tuple(sum({1<<i4[T,B,L,N] for N in P
                      if sector(a,b,c,d,e,(T,B,R,N))}) for T,B,L,R in r4)
@lru_cache(maxsize=180000)
def advance(mask,a,b,c,d,e):
    out=0; table=images(a,b,c,d,e)
    while mask:
        bit=mask&-mask; mask-=bit
        out|=table[bit.bit_length()-1]
    return out
@lru_cache(None)
def outer(mask):
    return sum({1<<i3[T,L,R] for j,(T,B,L,R) in enumerate(r4) if mask>>j&1})

# A metric entry contains bit i iff a walk of exactly i<=4 exists.
# Keep all such walks; they decide whether a new path closes a 3/5-cycle.
# On an eligible graph a useful walk of length <=4 can visit the new
# vertex at most once after erasing even backtracks.
pairs=tuple(combinations(range(4),2)); ID=0b10101
def leg(l): return sum(1<<i for i in range(l,5,2))
cat=[[sum(1<<k for k in range(5) if any((a>>j&1) and (b>>(k-j)&1)
                                         for j in range(k+1))) for b in range(32)]
     for a in range(32)]
bad=[[any((m>>i&1) and (i+s in (3,5)) for i in range(5))
      for s in range(7)] for m in range(32)]
def matrix(key):
    D=[[ID if i==j else 0 for j in range(4)] for i in range(4)]
    for (i,j),m in zip(pairs,key): D[i][j]=D[j][i]=m
    return D
def star(D,ends,ls,retain):
    for i,j in combinations(range(3),2):
        if bad[D[ends[i]][ends[j]]][ls[i]+ls[j]]: return None
    ds=[0]*len(D)
    for i in range(len(D)):
        for u,l in zip(ends,ls): ds[i]|=(D[i][u]<<l)&31
    a,b,c=retain
    def old(i,j): return D[i][j]|cat[ds[i]][ds[j]]
    return (old(a,b),old(a,c),ds[a],old(b,c),ds[b],ds[c])
@lru_cache(None)
def steps(key):
    D=matrix(key)
    return [(v,c,d,e) for c,d,e in product((1,2,3),repeat=3)
            if (v:=star(D,(0,1,3),(c,d,e),(0,1,2))) is not None]
def shortest(m): return (m & -m).bit_length()-1
@lru_cache(None)
def spokes(key): return tuple(shortest(key[j]) for j in (1,3,2,4))
@lru_cache(None)
def closures(key):
    a,b,c,d=spokes(key)
    return [(e,inv[a,c,e],one(a,b,c,d,e)) for e in (1,2,3) if not bad[key[5]][e]]

# Under the same exact four-port metric, a realized trace contained in
# another realized trace dominates it for finding missing colorings.
# Inclusion is preserved by adding sectors. Keep the actual antichain,
# not the intersection of signatures of mutually different strips.
queue=deque(); best=defaultdict(set)
def keep(key,m):
    S=best[key]
    if any((s&m)==s for s in S): return
    S.difference_update([s for s in S if (s&m)==m])
    S.add(m); queue.append((key,m))
seeds=0
for a,b,c,d,e in product((1,2,3),repeat=5):
    D=[[ID,leg(a+b),leg(a)],[leg(a+b),ID,leg(b)],[leg(a),leg(b),ID]]
    k=star(D,(0,1,2),(c,d,e),(0,1,2))
    if k is None: continue
    for v,f,g,l in steps(k):
        keep(v,advance(one(a,b,c,d,e),c,d,f,g,l)); seeds+=1
print("Four-port palette orbits / eligible two-sector seeds / initial metrics:",
      len(r4),seeds,len(best),flush=True)

checked=closed=processed=0; failure=None
while queue and monotonic()<limit:
    k,m=queue.popleft()
    if m not in best[k]: continue
    processed+=1
    for e,target,restriction in closures(k):
        got=outer(m&restriction)
        closed+=1
        if target&~got:
            failure=(k,m,e,target,got); break
    if failure: break
    a,b,c,d=spokes(k)
    for v,f,g,l in steps(k):
        keep(v,advance(m,c,d,f,g,l)); checked+=1
print("Processed minimal signatures / sector transitions / eligible closures:",
      processed,checked,closed,flush=True)
print("Metrics / minimal traces per metric histogram / remaining queue:",
      len(best),sorted(Counter(map(len,best.values())).items()),len(queue))
print("First failure (invariant only, NOT a fractional obstruction):",failure)
print("Every rooted bipyramid preserves the invariant, all ring lengths >=3:",
      not queue and failure is None,"seconds",round(monotonic()-start,1))
```
