```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def has_p6(A):
    U = (1 << len(A)) - 1
    def dfs(v, free, depth):
        nxt = free & A[v]
        if depth == 5:
            return bool(nxt)
        rest = free & ~A[v] & ~(1 << v)
        return any(dfs(w, rest, depth+1) for w in bits(nxt))
    return any(dfs(v, U ^ (1 << v), 1) for v in range(len(A)))

def twins(A, indices):
    G = A.copy()
    for v in indices:
        m = G[v]
        i = len(G)
        for u in bits(m):
            G[u] |= 1 << i
        G.append(m)
    return G

def guarded(B, a, b, c):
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
            for u in bits(m):
                s |= B[u]
            reach.append(s)
        V = W.copy()
        for u, m in enumerate(B):
            for d in bits(m):
                V[u] &= reach[d]
        if V == W:
            return seen, W[c], sum(s.bit_count() for s in W)
        W = V

def full(B, p):
    n = len(B)
    U = (1 << n)-1
    tabs = []
    for j in range(0,n,8):
        tab = np.zeros(256,dtype=np.uint32)
        for s in range(1,256):
            v = j+(s & -s).bit_length()-1
            tab[s] = int(tab[s & (s-1)]) | (B[v] if v<n else 0)
        tabs.append(tab)
    near = [list(bits(m)) for m in B]
    W = np.full((n,)*p,U,dtype=np.uint32)
    for i in range(p):
        sh = [1]*p
        sh[i] = n
        W &= np.array([U ^ m for m in B],dtype=np.uint32).reshape(sh)
    ix = tuple(zip(*combinations_with_replacement(range(n),p)))
    counts = [int(np.count_nonzero(W[ix]))]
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
            return dict(nonempty_multisets=counts,
                        min_safe=min(int(s).bit_count() for s in W[ix]),
                        pincer_mask=(int(W[0,2,4]) if p==3 else None))
        W = V
        counts.append(int(np.count_nonzero(W[ix])))

# Extend the three overlapping rooted C4 witnesses of turn 4 within the
# 2-subsets of six labels. The mobile cop and x are opposite on each C4.
# Besides deleting the 3-x edge for mask 34, each of the four additional
# vertices may be absent, present missing x, or present adjacent to x.
base = [(0,2),(1,4),(0,3),(1,2),(0,4),(1,3),(0,5),(2,3),(2,4),(3,4),(0,1)]
extra = [(1,5),(2,5),(3,5),(4,5)]
pairs = ((0,2,4),(0,4,2),(2,4,0))
for root in (34,42):
    counts = Counter()
    best = None
    for status in product(range(3), repeat=4):
        add = [(v,s) for v,s in zip(extra,status) if s]
        labels = base + [v for v,s in add]
        A = [0]*len(labels)
        for i,j in combinations(range(len(A)),2):
            edge = set(labels[i]).isdisjoint(labels[j])
            if i==3 and j==6:
                edge = root==42
            if i==6 and j>=11:
                edge = add[j-11][1]==2
            if edge:
                A[i] |= 1 << j
                A[j] |= 1 << i
        assert A[6] & 63 == root
        counts["tested_bases"] += 1
        if has_p6(A):
            continue
        counts["P6_free_bases"] += 1
        for mode, dup in (("escapes",(7,8,9)), ("all",range(len(A)))):
            G = twins(A,dup)
            B = [s | (1 << i) for i,s in enumerate(G)]
            cases = [guarded(B,*t) for t in pairs]
            if not all(w & 64 for _,w,_ in cases):
                counts[mode,"fails_guard_test"] += 1
                continue
            games = [full(B,p) for p in (1,2,3)]
            c = next((p for p in (1,2,3) if not games[p-1]["min_safe"]),4)
            counts[mode,"all_guards_survive",c] += 1
            gateways = sorted({G[v]&63 for z,s in enumerate(G) if not (s&63)
                               for v in bits(G[z]) if G[v]&63})
            special = {9,18,36,21,42}
            mixed = len(gateways)>=3 and bool(set(gateways)-special) and bool(set(gateways)&special)
            rank = (c,mixed,-len(G))
            if best is None or rank>best[0]:
                best = (rank, status, mode, G, cases, games, gateways)
    print("root",root,"counts",dict(counts),flush=True)
    if best:
        rank,status,mode,G,cases,games,gateways = best
        p6count = subsets = 0
        for T in combinations(range(len(G)),6):
            subsets += 1
            h = sum(1 << v for v in T)
            if sorted((G[v]&h).bit_count() for v in T) != [1,1,2,2,2,2]:
                continue
            seen = 1 << T[0]
            for _ in range(5):
                for v in tuple(bits(seen)):
                    seen |= G[v]&h
            p6count += seen==h
        assert p6count==0
        print("best",rank,status,mode,"earlier masks",
              [s&((1<<i)-1) for i,s in enumerate(G)],"gateways",gateways,
              "six_subsets/P6",subsets,p6count,
              "component/mobile-row/guarded-state-count",cases,
              "unrestricted",games,flush=True)
```
