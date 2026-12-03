```python
from itertools import combinations as C, permutations
from collections import defaultdict, Counter
import networkx as nx
import numpy as np

def mask(S):
    return sum(1 << i for i in S)

def code(A, S):
    return sum(((A[i] >> j) & 1) << h for h, (i, j) in enumerate(C(S, 2)))

def add(A, t):
    k = len(A)
    return [v | (((t >> i) & 1) << k) for i, v in enumerate(A)] + [t]

def has_p6(A):
    def dfs(v, forbidden, remaining):
        if not remaining:
            return True
        n = A[v] & ~forbidden
        while n:
            b = n & -n
            if dfs(b.bit_length()-1, forbidden | A[v] | (1 << v), remaining-1):
                return True
            n ^= b
        return False
    return any(dfs(i, 0, 5) for i in range(len(A)))

bad = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    a = [0]*6
    for i, j in zip(p, p[1:]):
        a[i] |= 1 << j
        a[j] |= 1 << i
    bad[code(a, range(5))].add(a[5] & 31)
good = {h:np.array([j not in w for j in range(32)], dtype=bool) for h,w in bad.items()}

def onegood(A, T, sets):
    keep = np.ones(len(T), dtype=bool)
    for S in sets:
        ok = good.get(code(A,S))
        if ok is None:
            continue
        v = np.zeros(len(T), np.uint8)
        for j,i in enumerate(S):
            v |= (((T >> i) & 1) << j).astype(np.uint8)
        keep &= ok[v]
    return keep

def allowed_core(G):
    for S in C(G,4):
        deg = sorted(d for _,d in G.subgraph(S).degree())
        if deg in ([1,1,2,2],[1,1,1,1],[0,1,1,2]):
            return False
    return True

def connected(A, S):
    b = mask(S)
    reach = 1 << S[0]
    while True:
        t = reach
        for i in S:
            if reach >> i & 1:
                t |= A[i] & b
        if t == reach:
            return reach == b
        reach = t

def core(G):
    h = len(G)
    q = (1 << h)-1
    return [(q ^ (1 << i)) | (1 << (i+h)) for i in range(h)] + [
        (1 << i) | (mask(G.neighbors(i)) << h) for i in range(h)
    ]

def forcing(G):
    h = len(G)
    q = (1 << h)-1
    A = core(G)
    assert not has_p6(A)
    B = add(A, q)
    assert not has_p6(B)
    T = np.arange(1 << (2*h), dtype=np.uint32)
    T = T[onegood(A, T, C(range(2*h), 5))]
    # A vertex missing the pinned clique must have a neighbor z in
    # the unpinned part of Q. It cannot itself be a clique vertex.
    # This z sees all pinned q_i and no pinned p_i.
    zero = T[(T & q) == 0]
    ok = onegood(B, zero | (1 << (2*h)),
                 (S+(2*h,) for S in C(range(2*h),4)))
    T = np.concatenate((T[(T & q) != 0], zero[ok]))
    for sz in range(1,6):
        cert = []
        for S in C(range(2*h),sz):
            b = mask(S)
            if not connected(A,S):
                continue
            d = b
            for i in S:
                d |= A[i]
            if d != (1 << (2*h))-1:
                continue
            if not np.any((T & b) == 0):
                cert.append(S)
        if cert:
            return sz,cert,len(T)
    return None,[],len(T)

atlas = nx.graph_atlas_g()
minimal = []
summary = Counter()
for h in range(1,7):
    for aid,g in enumerate(atlas):
        if len(g)!=h or not allowed_core(g):
            continue
        sz,ds,nt = forcing(g)
        summary[h,sz] += 1
        if not ds:
            continue
        contained = [mid for mid,H in minimal if any(
            nx.is_isomorphic(g.subgraph(S),H) for S in C(g,len(H)))]
        if not contained:
            minimal.append((aid,g))
            A=core(g)
            q=(1<<h)-1
            S=ds[0]; b=mask(S)
            failed=Counter()
            # Independent path-DFS audit, without lookup tables. Enumerate
            # only traces of a hypothetical vertex actually missing this D.
            for t in range(1<<(2*h)):
                if t & b:
                    continue
                if has_p6(add(A,t)):
                    failed["P6 without extra q"] += 1
                elif not(t&q) and has_p6(add(add(A,q),t|(1<<(2*h)))):
                    failed["P6 using extra q"] += 1
                else:
                    raise AssertionError(("uncovered trace",aid,S,t))
            print("MINIMAL",aid,"h",h,"private edges",list(g.edges()),
                  "dominating pins",S,"minimum",sz,"number of optimal sets",len(ds),
                  "admissible traces",nt,"direct DFS",dict(failed),flush=True)
        if h==6:
            print("six-core",aid,"minimum universal pin set",sz,
                  "minimal obstructions contained",contained or [aid],flush=True)

print("counts (number of pairs, minimum forcing connected set; None means no certificate)",
      sorted(summary.items(),key=lambda z:(z[0][0],z[0][1] or 99)),flush=True)
print("minimal private graphs:",[aid for aid,_ in minimal],flush=True)
```
