```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx

E = list(combinations(range(6), 2))
ei = {e:i for i,e in enumerate(E)}
def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(min(n,4)+1):
            for t in comp(n-i,k-1):
                yield (i,)+t

# h_i <= 4 because each vertex has at most 5*8 copies.
H = np.array(sorted((h for h in comp(10,6) if max(h)<=4),
                    key=lambda h:sum((3*x-5)**2 for x in h)),dtype=np.int16)
cuts = list(product(range(3),repeat=6))
D = np.array([[int(t==1)-int(t==2) for t in c] for c in cuts],np.int16)
W = np.array([[int(c[i]==2 and c[j]!=1)+int(c[j]==2 and c[i]!=1)
               for i,j in E] for c in cuts],np.int16)
delta = 9*(H @ D.T)
hp = (H%2) @ (1<<np.arange(6))
P = np.array([[(p&s).bit_count()%2 for p in range(64)] for s in range(64)],np.int16)
V = np.array([[int(i in e) for e in E] for i in range(6)],np.int16)
@lru_cache(maxsize=256)
def pieces(s):
    adj=[0]*6
    for z,(i,j) in enumerate(E):
        if s>>z&1:
            adj[i]|=1<<j
            adj[j]|=1<<i
    out=[]
    for c in cuts:
        left=sum(1<<i for i in range(6) if not c[i])
        parts=[]
        while left:
            bit=left&-left
            seen=todo=bit
            while todo:
                bit=todo&-todo
                todo^=bit
                add=adj[bit.bit_length()-1]&left&~seen
                seen|=add
                todo|=add
            left^=seen
            cross=sum(1<<z for z,(i,j) in enumerate(E)
                      if ((seen>>i&1 and c[j]==2) or (seen>>j&1 and c[i]==2)))
            parts.append((seen,cross))
        out.append(parts)
    return out

@lru_cache(maxsize=16)
def tau(s,o):
    T=np.zeros((64,729),np.int16)
    for k,parts in enumerate(pieces(s)):
        for mask,cross in parts:
            T[:,k]+=P[mask]^((cross&o).bit_count()%2)
    return T

def target(m):
    if sum(m)<45:
        return None
    d=V@m
    idx=np.flatnonzero(np.all(9*H<=d,axis=1))
    if not len(idx):
        return None
    w=W@m
    s=sum(1<<i for i,x in enumerate(m) if x)
    o=sum(1<<i for i,x in enumerate(m) if x%2)
    for j in range(0,len(idx),24):
        k=idx[j:j+24]
        lhs=delta[k]+w
        take=np.flatnonzero(np.all(lhs>=0,axis=1))
        if not len(take):
            continue
        good=np.flatnonzero(np.all(lhs[take]>=tau(s,o)[hp[k[take]]],axis=1))
        if len(good):
            return H[k[take[good[0]]]].tolist()
    return None

graphs=[]
for g in nx.graph_atlas_g():
    if len(g)==6:
        graphs.append(sum(1<<ei[tuple(sorted(e))] for e in g.edges()))
print("unlabelled support graphs",len(graphs),flush=True)
perms=[[ei[tuple(sorted((p[i],p[j])))] for i,j in E] for p in permutations(range(6))]
cap=np.zeros(1<<15,dtype=np.int16)
hist=defaultdict(Counter)
maxbad=-1
worst=None
at76=at85=0
for s in graphs:
    ind=np.array([(s>>i)&1 for i in range(15)],np.int16)
    z=int(ind.sum())
    orbit={sum(1<<p[i] for i in range(15) if s>>i&1) for p in perms}
    uniform=9
    for a in range(1,9):
        if target(a*ind) is not None:
            uniform=a
            break
    hist[z][uniform]+=1
    cap[list(orbit)]=uniform-1
    # For every high capacity a find the largest low capacity b<=a
    # admitting no factor. Only the monotone boundary needs testing.
    for a in range(9):
        lo,hi=-1,a+1
        while hi-lo>1:
            b=(lo+hi)//2
            if target(b+(a-b)*ind) is None:
                lo=b
            else:
                hi=b
        if lo<0:
            continue
        total=z*a+(15-z)*lo
        at76+=int(total>=76)
        at85+=int(total>=85)
        if total>maxbad:
            maxbad=total
            worst=(s,z,a,lo,(lo+(a-lo)*ind).tolist())

# A general profile's j-th largest capacity is <= cap[S_j] if it
# has no factor, where S_j is the support of its j largest entries.
dp=[0]*(1<<15)
prev=[0]*(1<<15)
for s in range(1,1<<15):
    bits=s
    best=-1
    while bits:
        bit=bits&-bits
        bits-=bit
        if dp[s^bit]>best:
            best=dp[s^bit]
            prev[s]=s^bit
    dp[s]=best+int(cap[s])
s=(1<<15)-1
stair=[0]*15
while s:
    t=prev[s]
    stair[(s^t).bit_length()-1]=int(cap[s])
    s=t
print("minimum feasible uniform capacities by support size (9=impossible at cap 8):",
      {z:dict(sorted(v.items())) for z,v in sorted(hist.items())})
print("max base-9 no-factor length for ALL two-level profiles",maxbad,
      "example (mask,size,high,low,capacities)",worst)
print("two-level bad boundary cases >=76 and >=85",at76,at85)
print("general no-factor length upper bound using only uniform subprofiles",dp[-1],
      "extreme staircase",stair,"actual feasible h",target(np.array(stair,np.int16)))
print("edge order",E)
```
