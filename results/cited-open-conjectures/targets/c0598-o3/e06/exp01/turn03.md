```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def path_count(g, k, stop=False):
    def dfs(x, avail, left):
        nxt = g[x] & avail
        if left == 1:
            return nxt.bit_count()
        total = 0
        for y in bits(nxt):
            total += dfs(y, avail & ~g[x], left-1)
            if stop and total:
                break
        return total
    total = 0
    for x in range(len(g)):
        total += dfs(x, ((1 << len(g))-1) ^ (1 << x), k-1)
        if stop and total:
            return True
    return False if stop else total//2

def base(drop):
    # A is a minimal label cover. Its omitted labels form a maximal
    # independent set in the label graph. The new vertex z is private to b.
    deleted = {(0,1),(2,3),(4,5)} if drop else set()
    A = tuple(range(4 if drop else 5))
    pairs = [p for p in combinations(range(6),2) if p not in deleted]
    q = len(pairs)
    b,z = q+len(A),q+len(A)+1
    g = [0]*(z+1)
    def edge(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for i,j in combinations(range(q),2):
        if not set(pairs[i]).intersection(pairs[j]):
            edge(i,j)
    for i,p in enumerate(pairs):
        for j,a in enumerate(A,q):
            if a in p:
                edge(i,j)
    for i,j in combinations(range(q,b+1),2):
        edge(i,j)
    edge(b,z)
    perms = []
    for p in permutations(range(6)):
        if {p[a] for a in A} != set(A):
            continue
        image = [tuple(sorted((p[i],p[j]))) for i,j in pairs]
        if set(image)==set(pairs):
            perms.append([pairs.index(t) for t in image])
    return g,pairs,list(range(q,b)),b,z,perms

def extension(g,z,mask):
    h = g[:]
    h[z] |= mask
    for i in bits(mask):
        h[i] |= 1<<z
    return h

def restricted(g,A,b):
    # All unordered openings containing b and at least one member of A.
    n = len(g)
    C = np.array([c for c in combinations_with_replacement(range(n),3)
                  if b in c and any(i in A for i in c)], dtype=np.intp)
    closed = np.array([v | 1<<i for i,v in enumerate(g)],dtype=np.uint64)
    adj = np.array([[int(closed[i]) >> j & 1 for j in range(n)]
                    for i in range(n)],dtype=bool)
    legal = np.zeros((len(C),len(C)),dtype=bool)
    for p in permutations(range(3)):
        legal |= (adj[C[:,0,None],C[None,:,p[0]]] &
                  adj[C[:,1,None],C[None,:,p[1]]] &
                  adj[C[:,2,None],C[None,:,p[2]]])
    assert np.all(legal.diagonal()) and np.array_equal(legal,legal.T)
    full = np.uint64((1<<n)-1)
    X = full ^ np.bitwise_or.reduce(closed[C],axis=1)
    hist = []
    while True:
        hist.append((sum(int(t).bit_count() for t in X),int(np.count_nonzero(X))))
        reachable = np.zeros_like(X)
        for i,h in enumerate(closed):
            reachable |= np.where(X & h,np.uint64(1<<i),np.uint64(0))
        Y = X & np.bitwise_and.reduce(np.where(legal,reachable[None,:],full),axis=1)
        if np.array_equal(X,Y):
            return len(C), hist
        X = Y

for drop in (False,True):
    g,pairs,A,b,z,perms = base(drop)
    q = len(pairs)
    assert not path_count(g[:-1] if False else [u & ((1<<z)-1) for u in g[:z]],6,True)
    # The unextended marked seed must resist pair switching.
    print("base",drop,restricted([u & ((1<<z)-1) for u in g[:z]],A,b),flush=True)
    full=(1<<q)-1
    unseen=set(range(1,full+1))
    orbitstats=Counter()
    totalstats=Counter()
    bysize=Counter()
    while unseen:
        mask=min(unseen)
        orb={sum(1<<p[i] for i in bits(mask)) for p in perms}
        unseen.difference_update(orb)
        h=extension(g,z,mask)
        if path_count(h,6,True):
            tag="has_P6"
        else:
            assert all(any(((h[v] >> d) & 1) and
                           all(not ((h[v] >> e) & 1) for e in A+[b] if e!=d)
                           for v in list(range(q))+[z]) for d in A+[b])
            openings,hist=restricted(h,A,b)
            tag="robber" if hist[-1][1]==openings else "cops"
            bysize[(mask.bit_count(),tag)]+=1
            if tag=="robber" and orbitstats[tag]<3:
                print("survivor",drop,[pairs[i] for i in bits(mask)],
                      openings,hist,"P5",path_count(h,5),flush=True)
        orbitstats[tag]+=1
        totalstats[tag]+=len(orb)
    print("deleted_matching",drop,"symmetry_order",len(perms),
          "orbits",dict(orbitstats),"labelled",dict(totalstats),
          "P6-free orbit counts by (trace size,winner)",sorted(bysize.items()),flush=True)
```
