```python
from itertools import combinations
from functools import cache
from math import comb
from collections import Counter
import numpy as np

n = 15
def edge(a,b):
    return tuple(sorted((a,b)))
short = sorted({edge(a,(a+d)%n) for a in range(n) for d in (2,3)})
idx = {p:i for i,p in enumerate(short)}
ear = 1 << idx[0,2]
def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b
def rot(P,r):
    return tuple(sorted(idx[edge((short[i][0]+r)%n,(short[i][1]+r)%n)] for i in P))
def decode(O):
    return tuple(short[i] for i in O[0])
def cat(j):
    return comb(2*j,j)//(j+1)

@cache
def triang(a,b):
    if b-a<=2:
        return np.zeros(1,dtype=np.uint32)
    parts=[]
    for j in range(a+1,b):
        new=sum(1<<idx[p] for p in ((a,j),(j,b)) if p in idx)
        parts.append((triang(a,j)[:,None] | triang(j,b)[None,:] | np.uint32(new)).ravel())
    return np.concatenate(parts)

T=triang(0,n-1)
S=T[(T&ear)!=0]
X=T[(T&ear)==0]
assert len(T)==cat(13) and len(S)==cat(12)
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
sx=[pack((S&(1<<i))!=0) for i in range(len(short))]
xx=[pack((X&(1<<i))!=0) for i in range(len(short))]
sf=(1<<len(S))-1
xf=(1<<len(X))-1

orbits=set()
for h in (2,3,4):
    for P in combinations(range(len(short)),h):
        if any(cross(short[i],short[j]) for i,j in combinations(P,2)):
            continue
        O=tuple(sorted({rot(P,r) for r in (0,5,10)}))
        if all(set(p).intersection(q) for p,q in combinations(O,2)):
            orbits.add(O)
O=sorted(orbits,key=lambda o:(len(o[0]),o))
N=len(O)
outside=[]; lost=[]; masks=[]
for orbit in O:
    x=y=0
    for p in orbit:
        completions=xf
        hits=0
        for i in p:
            completions &= xx[i]
            hits |= sx[i]
        x |= completions
        y |= sf ^ hits
    outside.append(x); lost.append(y)
    masks.append(tuple(sum(1<<i for i in p) for p in orbit))
xc=list(map(int.bit_count,outside))
yc=list(map(int.bit_count,lost))
active={i for i in range(N) if xc[i]}
print("n=15 orbits, orbits adding outsiders, star size:",N,len(active),len(S))
adj=[set() for _ in range(N)]
best1=max((xc[i]-yc[i],xc[i],yc[i],i) for i in active)
best2=None
edges=0
for i in range(N):
    for j in range(i):
        if not all(masks[i][0]&p for p in masks[j]):
            continue
        edges+=1
        if i not in active or j not in active:
            continue
        adj[i].add(j);adj[j].add(i)
        x=(outside[i]|outside[j]).bit_count()
        y=(lost[i]|lost[j]).bit_count()
        row=(x-y,x,y,i,j)
        if best2 is None or row>best2:
            best2=row
print("all compatible pairs:",edges)
print("best single adding outsiders (gain,x,y,seed):",*best1[:3],decode(O[best1[3]]))
print("best compatible pair with both adding outsiders (gain,x,y,seeds):",
      *best2[:3],*[decode(O[i]) for i in best2[3:]])

# Any winning clique containing i must draw *all* its outsiders from the
# union over i and its remaining neighbors, and must lose at least lost[i].
# The same bound with both loss masks is valid for deleting a pair.
rounds=0
while active:
    rounds+=1
    ub={}
    for i in active:
        u=outside[i]
        for j in adj[i]:
            u |= outside[j]
        ub[i]=u.bit_count()
    dead={i for i in active if ub[i]<=yc[i]}
    if dead:
        active-=dead
        for i in active:
            adj[i].difference_update(dead)
    removed=0
    for i in sorted(active):
        for j in tuple(adj[i]):
            if j<i and (lost[i]|lost[j]).bit_count()>=min(ub[i],ub[j]):
                adj[i].remove(j); adj[j].remove(i)
                removed+=1
    print("peel round, deleted vertices, removed edges, remaining vertices and edges:",
          rounds,len(dead),removed,len(active),sum(len(adj[i]) for i in active)//2,flush=True)
    if not dead and not removed:
        break
if active:
    print("surviving orbit shapes:",sorted(Counter((len(O[i][0]),len(O[i])) for i in active).items()))
else:
    print("Certified: no compatible union in this n=15 domain has positive gain.")
```
