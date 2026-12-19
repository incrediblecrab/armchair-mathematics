```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import networkx as nx

M = [0,1,1,1,1,18,20,24,104,164,194,104,164,194,120,18833,9249,4673,46616,32888]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def union(it):
    return reduce(or_, it, 0)
base = M.copy()
for i,s in enumerate(M):
    for j in bits(s):
        base[j] |= 1<<i
B = len(base)
BN = [a|1<<i for i,a in enumerate(base)]
V0 = (1<<B)-1
assert all(union(BN[i] for i in t)!=V0 for t in combinations(range(B),3))
def biclique(t):
    return any(all(base[a]>>b&1 for a in t for b in t
                   if (a in L) != (b in L))
               for k in (1,2,3) for L in combinations(t,k) if t[0] in L)
Ds = [t for t in combinations(range(B),4)
      if union(BN[i] for i in t)==V0 and biclique(t)]
print("minimum biclique size 4; base minimum vertex sets",len(Ds),flush=True)

def test(m):
    n = m*B
    V = (1<<n)-1
    A = [union(1<<j for j in range(n) if base[i//m]>>(j//m)&1 or
               (m==4 and i//m==j//m and (i-j)%4 in (1,3))) for i in range(n)]
    N = [s|1<<i for i,s in enumerate(A)]
    adj = [tuple(bits(s)) for s in N]
    @lru_cache(maxsize=60000)
    def dil(s):
        return union(N[r] for r in bits(s))

    # S[a,b][c] is the exact indefinitely evasive fiber while a,b stay
    # on duty and the cop at c can move anywhere in the graph.
    S, H = {}, {}
    guardhist = Counter()
    if m==1:
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from((i,j) for i in range(n) for j in bits(A[i]) if j>i)
    for a,b in combinations_with_replacement(range(n),2):
        rem = V & ~(N[a]|N[b])
        if m==1:
            sub = g.subgraph(list(bits(rem)))
            H[a,b] = union(1<<i for cc in nx.connected_components(sub)
                           if len(cc)>=4 and not nx.is_chordal(sub.subgraph(cc)) for i in cc)
        else:
            # Opposite an occupied bag vertex is isolated; every remaining
            # unoccupied safe bag induces a complete rooted witness of order 4.
            H[a,b] = union(15<<(4*j) for j in bits(V0 & ~(BN[a//4]|BN[b//4])))
        safe = [rem & ~s for s in N]
        x = safe
        rounds = 0
        while True:
            w = [dil(s) for s in x]
            y = [s & reduce(and_,(w[j] for j in adj[i]),V) if s else 0
                 for i,s in enumerate(safe)]
            if y==x:
                break
            rounds += 1
            x = y
        assert all(not (s & ~H[a,b]) for s in x)
        S[a,b] = x
        guardhist[rounds] += 1
    print("order",n,"fixed-pair tables by strict rounds to stabilization",
          sorted(guardhist.items()),flush=True)
    @lru_cache(maxsize=None)
    def joint(t):
        a,b,c = t
        safe = V & ~(N[a]|N[b]|N[c])
        hole = safe & H[a,b] & H[a,c] & H[b,c]
        exact = S[a,b][c] & S[a,c][b] & S[b,c][a]
        assert not (exact & ~hole)
        return hole,exact
    @lru_cache(maxsize=None)
    def pred(C):
        start = V & ~union(N[c] for c in C)
        masks = [start,start]
        moves = sorted({tuple(sorted(t)) for t in product(*(adj[c] for c in C))})
        for T in moves:
            h,s = joint(T)
            masks[0] &= dil(h)
            masks[1] &= dil(s)
            if not masks[0]:
                break
        return tuple(masks)
    profiles = Counter()
    for d in Ds:
        t = tuple(m*i for i in d)
        f = [pred(C) for C in combinations(t,3)]
        profiles[tuple(sum(bool(x[j]) for x in f) for j in (0,1))] += 1
    print("minimum bicliques by (# cycle-viable omissions,# exact-viable omissions);"
          " one representative per projected 4-set",sorted(profiles.items()),flush=True)

    for i in range(4):
        C = tuple(m*j for j in range(4) if j!=i)
        r = (4+i)*m
        moves = sorted({tuple(sorted(t)) for t in product(*(adj[c] for c in C))})
        hist = Counter()
        first = None
        for T in moves:
            h,s = joint(T)
            hr,sr = N[r]&h,N[r]&s
            hist[bool(hr),bool(sr)] += 1
            if hr and not sr and first is None:
                a,b,c = T
                first = (T,[(q,next((u,v,w) for u,v,w in ((a,b,c),(a,c,b),(b,c,a))
                                    if not (S[u,v][w]>>q&1))) for q in bits(hr)])
        print("omission, root, distinct moves, (#joint hole reply?,#joint exact reply?) bins,"
              " first separation (move; reply: defeating guards and mobile):",
              i,r,len(moves),sorted(hist.items()),first,flush=True)
    dil.cache_clear()

for m in (1,4):
    test(m)
```
