```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
import networkx as nx
import shutil
from importlib.util import find_spec

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def p6(A):
    def go(u, forbid, left):
        opts = A[u] & ~forbid
        if left == 1:
            return bool(opts)
        f = forbid | A[u] | (1 << u)
        return any(go(j, f, left-1) for j in bits(opts))
    return any(go(i, 1 << i, 5) for i in range(len(A)))

def grow(A, row):
    t = len(A)
    return tuple(a | (((row >> i) & 1) << t) for i,a in enumerate(A)) + (row,)

def trapped(A, U, cops):
    # Robber confined to U; cops can move throughout A. Ordered cop tuples
    # permit factorization of the universal quantifier over simultaneous moves.
    import numpy as np
    n = len(A)
    closed = [a | (1 << i) for i,a in enumerate(A)]
    moves = [list(bits(a)) for a in closed]
    uc = [closed[i] & U for i in range(n)]
    @lru_cache(None)
    def pred(s):
        if not s:
            return 0
        b = s & -s
        return uc[b.bit_length()-1] | pred(s-b)
    shape = (n,)*cops
    T = np.full(shape, U, dtype=np.int32)
    for k in range(cops):
        t = [1]*cops
        t[k] = n
        T &= np.array([U & ~c for c in closed], dtype=np.int32).reshape(t)
    while T.all():
        vals, inv = np.unique(T, return_inverse=True)
        M = np.array([pred(int(s)) for s in vals], dtype=np.int32)[inv].reshape(shape)
        for k in range(cops):
            M = np.moveaxis(M, k, 0)
            M = np.stack([np.bitwise_and.reduce(M[m], axis=0) for m in moves])
            M = np.moveaxis(M, 0, k)
        W = T & M
        if np.array_equal(T, W):
            return True
        T = W
    return False

# High-degree branch of the order-23 problem. Start with the Petersen graph
# (unique 3-cop graph of order ten) and all of its one-vertex extensions.
P = list(combinations(range(5), 2))
P = tuple(sum(1 << j for j,b in enumerate(P) if not set(a)&set(b)) for a in P)
extensions = [P]
for s in range(1, 1024):
    A = grow(P, s)
    if not p6(A) and trapped(A, 2047, 2):
        B = nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})
        if not any(nx.is_isomorphic(B,H) for H in extensions[1:]):
            extensions.append(B)
graphs = [P]+[tuple(sum(1<<j for j in H[i]) for i in range(11)) for H in extensions[1:]]
for R in graphs:
    n = len(R)
    d = 22-n
    U = (1<<n)-1
    counts = Counter()
    for s in range(1, 1<<n):
        if s.bit_count() >= d:
            continue
        if any(R[i].bit_count() >= d for i in bits(s)):
            continue
        B = grow(R,s)
        if p6(grow(B,1<<n)):
            continue
        counts["P6-free_nonempty_rows"] += 1
        if trapped(B,U,2):
            counts["resist_two_roamers"] += 1
    print("outer Delta",d,"R",R,dict(counts),flush=True)

# To make the residual census independent of assuming Petersen containment:
# for an inclusion-minimal connected 3-cop induced core H, the projection
# argument now gives non-one-cop-win components outside every N_H[w].
# Count possible antineighborhoods B and nonempty attachment rows at a
# maximum-degree root w of H. Up to order 12 these B are all in the atlas:
# degree <=3 implies order <=10 by the domination theorem; otherwise |B|<=7.
# Hence |B|<8 throughout, so two non-cop-win components cannot fit.
atlas = {}
for g in nx.graph_atlas_g():
    n = len(g)
    if 4 <= n <= 7 and nx.is_connected(g):
        B = tuple(sum(1<<j for j in g[i]) for i in range(n))
        if not p6(B) and trapped(B,(1<<n)-1,1):
            atlas.setdefault(n,[]).append(B)

@lru_cache(None)
def inner_rows(B,d):
    n = len(B)
    U = (1<<n)-1
    return tuple(s for s in range(1,U+1) if s.bit_count()<d
                 and all(B[i].bit_count()<d for i in bits(s))
                 and not p6(grow(grow(B,s),1<<n))
                 and trapped(grow(B,s),U,1))

for N in (10,11,12):
    for d in range(3 if N==10 else 4,N-4):
        n = N-1-d
        ledger = Counter()
        for B in atlas.get(n,[]):
            if max(a.bit_count() for a in B)>d:
                continue
            ledger[len(inner_rows(B,d))] += 1
        print("inner core order,degree,|B|",N,d,n,
              "admissible row count -> antineighborhoods",sorted(ledger.items()))
print("optional canonical-label tools",
      {p:shutil.which(p) is not None for p in ("geng","nauty-geng","labelg","nauty-labelg")},
      {p:find_spec(p) is not None for p in ("pynauty","igraph")})
```
