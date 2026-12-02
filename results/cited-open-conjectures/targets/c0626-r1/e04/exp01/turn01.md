```python
import numpy as np
from collections import Counter

# Point 5*x+y denotes (x,y) in F_5^2.
def add(p, q):
    return 5*((p//5 + q//5) % 5) + (p%5 + q%5) % 5

F = (1 << 25)-1
rep = sum(1 << (25*k) for k in range(10))
moves = []
for p in range(25):
    masks = {}
    for q in range(25):
        d = 25 + add(p,q)-q
        masks[d] = masks.get(d,0) | (1 << q)
    m = [(v*rep,d) for d,v in masks.items()]
    moves.append((m + [(0,0)]*4)[:4])

def step(D,p):
    (a,i),(b,j),(c,k),(d,l) = moves[p]
    return D | ((D&a)<<i) | ((D&b)<<j) | ((D&c)<<k) | ((D&d)<<l)

bad = 1 << 250
# All 12,000 affine permutations. Their translations preserve ten-term zeros.
lin = [(a,b,c,d) for a in range(5) for b in range(5)
       for c in range(5) for d in range(5) if (a*d-b*c)%5]
params = np.array([(*h,u,v) for h in lin for u in range(5) for v in range(5)],
                  dtype=np.int16).T
a,b,c,d,u,v = params
perm = np.array([5*((a*(p//5)+b*(p%5)+u)%5) + (c*(p//5)+d*(p%5)+v)%5
                 for p in range(25)],dtype=np.uint8)
img = np.left_shift(np.uint32(1),perm.astype(np.uint32))
seen = np.zeros(1<<25,dtype=bool)
level = [((),0,1)]
support_counts = []
raw = Counter()
orbits = {16:set(),17:set(),18:set()}
exceptional = {16:set(),17:set(),18:set()}

def multiplicities(S,mask,D,images):
    n = len(S)
    stab = np.flatnonzero(images == mask)
    pos = {p:i for i,p in enumerate(S)}
    perms = sorted(set(tuple(pos[int(perm[p,h])] for p in S) for h in stab))
    counts = [1]*n
    def dfs(start,size,T):
        if size >= 16:
            raw[size] += 1
            key = min(tuple(counts[i] for i in f) for f in perms)
            prof = tuple(zip(S,key))
            orbits[size].add(prof)
            if ((T>>200)&F) != F:
                exceptional[size].add(prof)
        if size == 18:
            return
        for i in range(start,n):
            U = step(T,S[i])
            if not (U & bad):
                counts[i] += 1
                dfs(i,size+1,U)
                counts[i] -= 1
    dfs(0,n,D)

while level:
    n = len(level[0][0])
    support_counts.append(len(level))
    nxt = []
    for S,mask,D in level:
        images = np.zeros(perm.shape[1],dtype=np.uint32)
        for p in S:
            images |= img[p]
        if n:
            multiplicities(S,mask,D,images)
        if n == 18:
            continue
        for p in range(25):
            bit = 1<<p
            z = mask|bit
            if z == mask or seen[z]:
                continue
            seen[images|img[p]] = True
            T = step(D,p)
            if not T & bad:
                nxt.append((tuple(sorted((*S,p))),z,T))
    print("support",n,"free support orbits",len(level),
          "cumulative multiset orbits",[len(orbits[i]) for i in (16,17,18)],flush=True)
    level = nxt

for size in (16,17,18):
    print("SIZE",size,"orbits",len(orbits[size]),"eight-term exceptions",len(exceptional[size]))
    for prof in sorted(exceptional[size]):
        D = 1
        for p,m in prof:
            for _ in range(m):
                D = step(D,p)
        assert not D & bad
        holes = [i for i in range(25) if not ((D>>(200+i))&1)]
        print("P",prof,"missing",holes)
```
