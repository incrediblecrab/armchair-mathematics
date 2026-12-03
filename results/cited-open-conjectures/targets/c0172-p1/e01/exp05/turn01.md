```python
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations
from functools import lru_cache
import numpy as np

# h=0, L=1, R=2. Glue hR of each disk to hL of the next by matching endpoints.
# Faces of the octahedron minus its outer triangle hLR, plus the outer ear LRt.
octfaces = [(0,1,5),(0,5,6),(0,6,2),(2,6,4),(2,4,1),
            (1,4,5),(4,5,6),(1,2,3)]
def faces(F):
    return tuple(sorted(tuple(sorted(f)) for f in F))

def incid(F):
    D = defaultdict(list)
    for f in F:
        for i in range(3):
            D[tuple(sorted((f[(i+1)%3],f[(i+2)%3])))].append(f[i])
    return D

def flips(F):
    D = incid(F)
    for (u,v), opp in D.items():
        if len(opp) != 2:
            continue
        a,b = opp
        if tuple(sorted((a,b))) in D:
            continue
        old = {tuple(sorted((u,v,a))),tuple(sorted((u,v,b)))}
        yield (u,v), faces((set(F)-old) | {(a,b,u),(a,b,v)})

def orbit(F, interior):
    F = faces(F)
    n = 1+max(max(f) for f in F)
    maps = []
    for p in permutations(interior):
        m = list(range(n))
        for i,j in zip(interior,p): m[i] = j
        maps.append(m)
    def canon(F):
        if len(maps)==1: return F
        return min(faces(tuple(m[v] for v in f) for f in F) for m in maps)
    base = canon(F)
    seen = {base}
    q = deque([base])
    while q:
        F = q.popleft()
        yield F
        for _,G in flips(F):
            key = canon(G)
            if key not in seen:
                seen.add(key)
                q.append(key)

def fan(b, center=False):
    cycle = [0,1,*range(3,b),2]
    if center:
        return [(b,cycle[i-1],cycle[i]) for i in range(b)]
    return [(0,cycle[i],cycle[i+1]) for i in range(1,b-1)]

@lru_cache(None)
def arrays(n):
    k = np.arange(4**(n-1),dtype=np.uint32)
    c = np.array([np.zeros_like(k)]+[(k>>(2*i))&3 for i in range(n-1)],dtype=np.uint8)
    return c, np.uint8(1)<<c

pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
def local(F):
    n = 1+max(max(f) for f in F)
    c,b = arrays(n)
    nbr = [set() for _ in range(n)]
    for u,v in incid(F): nbr[u].add(v); nbr[v].add(u)
    masks = [np.bitwise_or.reduce(b[list(s)],axis=0) for s in nbr]
    ok = np.ones(c.shape[1],dtype=bool)
    for v in range(3,n): ok &= pc[masks[v]] >= min(3,len(nbr[v]))
    # Bits 0..3: L,R colors; then the L, R and h open-neighborhood masks.
    sig = (c[1].astype(np.uint32) | (c[2].astype(np.uint32)<<2) |
           (masks[1].astype(np.uint32)<<4) | (masks[2].astype(np.uint32)<<8) |
           (masks[0].astype(np.uint32)<<12))
    return np.unique(sig[ok]), int(ok.sum())

# An obligation * means that the side already sees >=3 colors locally.
# A numbered obligation requests just that one nonhub color in addition to h.
def obligations(rel,l,r):
    a=rel[(rel&15)==l+4*r]
    def tests(x):
        return [np.ones(len(x),bool), *((x & (1<<j))!=0 for j in (1,2,3)), pc[x]>=3]
    A=tests((a>>4)&15); B=tests((a>>8)&15)
    return {(i,j) for i in range(5) for j in range(5) if np.any(A[i]&B[j])}

base=faces(octfaces)
after=dict(flips(base))[(1,2)]
double=dict(flips(after))[(5,6)]
for name,F in [('oct',base),('LR->xt, yz->hx',double)]:
    rel,total=local(F)
    print(name,'private-valid',total,'distinct full records',len(rel),
          'ordered L,R pairs',sorted({(int(s)&3,(int(s)>>2)&3) for s in rel}),
          'obligations at 1,2',sorted(obligations(rel,1,2)),flush=True)

families = [('octahedral disk: all flips',octfaces,(4,5,6)),
            ('heptagon: all diagonals',fan(7),()),
            ('heptagon with interior center: all flips',fan(7,True),(7,)),
            ('octagon (hub plus seven): all diagonals',fan(8),())]
for name,F,I in families:
    seenrel=set(); lo=10**9; hi=0; count=0
    common={p:set((i,j) for i in range(5) for j in range(5)) for p in [(1,2),(1,1)]}
    profiles=Counter()
    for G in orbit(F,I):
        count+=1
        rel,_=local(G)
        seenrel.add(rel.astype('<u2').tobytes())
        lo=min(lo,len(rel)); hi=max(hi,len(rel))
        for p in common:
            obs=obligations(rel,*p)
            common[p] &= obs
            if p==(1,2): profiles[frozenset(obs)]+=1
    print(name,'disks',count,'distinct exact relations',len(seenrel),
          'record range',(lo,hi),'distinct 1,2 obligation profiles',len(profiles),
          'common obligations (4 means *)',{p:sorted(o) for p,o in common.items()},flush=True)
```
