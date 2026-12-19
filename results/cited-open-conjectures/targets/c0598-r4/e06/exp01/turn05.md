```python
from itertools import combinations
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def add(A, m):
    n = len(A)
    return [s | (((m >> i) & 1) << n) for i,s in enumerate(A)] + [m]

def path6(A):
    U = (1 << len(A)) - 1
    def dfs(v, free, depth):
        nxt = free & A[v]
        if depth == 5:
            return bool(nxt)
        rest = free & ~A[v] & ~(1 << v)
        return any(dfs(w, rest, depth+1) for w in bits(nxt))
    return any(dfs(v, U ^ (1 << v), 1) for v in range(len(A)))

pairs = ((0,2,4), (0,4,2), (2,4,0))
def confined(B, a, b, c):
    allow = ((1 << len(B))-1) & ~(B[a] | B[b])
    seen = todo = 64
    while todo:
        t = todo & -todo
        new = B[t.bit_length()-1] & allow & ~seen
        todo = (todo ^ t) | new
        seen |= new
    W = [seen & ~s for s in B]
    while True:
        reach = []
        for m in W:
            s = 0
            for r in bits(m):
                s |= B[r]
            reach.append(s)
        V = W.copy()
        for u, m in enumerate(B):
            for d in bits(m):
                V[u] &= reach[d]
        if V == W:
            return seen, W[c], sum(s.bit_count() for s in W)
        W = V

def unrestricted(B, p):
    n = len(B)
    U = (1 << n)-1
    near = [list(bits(m)) for m in B]
    tabs = []
    for j in range(0,n,8):
        tab = np.zeros(256,dtype=np.uint32)
        for s in range(1,256):
            v = j + (s & -s).bit_length()-1
            tab[s] = int(tab[s & (s-1)]) | (B[v] if v<n else 0)
        tabs.append(tab)
    W = np.full((n,)*p,U,dtype=np.uint32)
    for i in range(p):
        shape = [1]*p
        shape[i] = n
        W &= np.array([U ^ s for s in B],dtype=np.uint32).reshape(shape)
    rounds = [int(np.count_nonzero(W))]
    while True:
        Q = np.zeros_like(W)
        for j,t in enumerate(tabs):
            Q |= t[(W >> (8*j)) & 255]
        for j in range(p):
            F = np.moveaxis(Q,j,0)
            Q = np.moveaxis(np.stack([np.bitwise_and.reduce(F[vs],axis=0)
                                      for vs in near]),0,j)
        V = Q & W
        if np.array_equal(V,W):
            return bool(np.all(W)), rounds
        W = V
        rounds.append(int(np.count_nonzero(W)))

# Strengthen the mask-34 test to a nondominating C6 with mixed gateways.
# Start with the three C4 witnesses through x=6 from turn 4. Name a single
# zero z=10 and one nonspecial gateway g=11. Impose no g-to-core constraints
# except its cycle mask; duplicate the escapes after adjoining both vertices.
C = [(1 << ((v+1)%6)) | (1 << ((v-1)%6)) for v in range(6)]
base = C
for m in (34,82,100,73):
    base = add(base,m)
special = {9,18,36,21,42}
gmasks = [m for m in range(1,64) if m not in special
          and not path6(add(add(C,m),1 << 6))]
stats, profiles, copnums = Counter(), Counter(), Counter()
first = None
for zset in range(8):
    if zset.bit_count() < 2:
        continue
    Z = add(base,zset << 7)
    if path6(Z):
        continue
    stats["valid_zero_attachments"] += 1
    for m in gmasks:
        for tail in range(16):
            G = add(Z,m | (tail << 6) | (1 << 10))
            stats["mixed_extensions_tested"] += 1
            if path6(G):
                continue
            for v in (7,8,9):
                G = add(G,G[v])
            # An induced P6 has no false twins, so each expanded graph is
            # P6-free too. Check the first printed example again independently.
            stats["P6_free"] += 1
            B = [s | (1 << v) for v,s in enumerate(G)]
            cases = [confined(B,*t) for t in pairs]
            profile = tuple(bool(w & 64) for _,w,_ in cases)
            profiles[profile] += 1
            if not all(profile):
                continue
            stats["all_three"] += 1
            games = [unrestricted(B,p) for p in (1,2,3)]
            c = next((p for p in (1,2,3) if not games[p-1][0]),4)
            copnums[c] += 1
            if first is None or c > first[0]:
                # Degree multiset alone would also accept C3 + P3.
                p6 = 0
                subsets = 0
                for T in combinations(range(len(G)),6):
                    subsets += 1
                    h = sum(1 << v for v in T)
                    if sorted((G[v] & h).bit_count() for v in T) != [1,1,2,2,2,2]:
                        continue
                    seen = 1 << T[0]
                    for _ in range(5):
                        for u in tuple(bits(seen)):
                            seen |= G[u] & h
                    p6 += seen == h
                assert not p6
                first = (c, dict(masks=[s & ((1<<i)-1) for i,s in enumerate(G)],
                                 gateways=sorted({G[v] & 63 for v in bits(G[10])}),
                                 six_subsets=subsets,induced_P6=p6,
                                 guard_component_rootrow_statecount=cases,
                                 unrestricted=games))
print("root34, non-dominating C6, mixed gateways:",dict(stats),
      "profiles",dict(profiles),"cop numbers (4 means >=4)",dict(copnums),
      "witness",first)
```
