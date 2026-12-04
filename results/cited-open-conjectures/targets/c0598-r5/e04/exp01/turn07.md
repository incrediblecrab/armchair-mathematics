```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
import numpy as np

# Every component K of G-N[0] has a neighbor w adjacent to 0.
# Classify all possible boundary masks for K=KG(t,2), t=5,6,7.
# A mask is a graph on t symbols, so the graph atlas gives all orbits.
atlas = nx.graph_atlas_g()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def has_p6(A):
    def dfs(v, left, k):
        if k == 6:
            return True
        return any(dfs(y, left & ~A[v], k+1) for y in bits(left & A[v]))
    full = (1 << len(A))-1
    return any(dfs(v, full ^ (1 << v), 1) for v in range(len(A)))

def comps(A, left):
    while left:
        todo = left & -left
        part = todo
        while todo:
            b = todo & -todo
            todo ^= b
            z = A[b.bit_length()-1] & left & ~part
            todo |= z
            part |= z
        yield part
        left ^= part

def copwin(A, part):
    while part & (part-1):
        for v in bits(part):
            nv = (A[v] | (1 << v)) & part
            if any(not (nv & ~(A[y] | (1 << y))) for y in bits(nv ^ (1 << v))):
                part ^= 1 << v
                break
        else:
            return False
    return True

def game(A, d, region):
    n = len(A)
    N = np.array([s | (1 << i) for i,s in enumerate(A)],dtype=np.uint32)
    nb = [list(bits(int(s))) for s in N]
    D = np.full((n,)*d,region,dtype=np.uint32)
    for i in range(d):
        sh = [1]*d
        sh[i] = n
        D &= ~N.reshape(sh)
    while True:
        E = np.zeros_like(D)
        for j in bits(region):
            E |= ((D >> j) & 1)*N[j]
        for i in range(d):
            T = np.moveaxis(E,i,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(T[L],axis=0) for L in nb]),0,i)
        E &= D
        if np.array_equal(D,E):
            return bool(np.all(D != 0)), int(np.count_nonzero(D))
        D = E

for t in (5,6,7):
    pairs = list(combinations(range(t),2))
    n = len(pairs)
    F = (1 << n)-1
    A = [sum(1 << j for j,r in enumerate(pairs) if set(q).isdisjoint(r)) for q in pairs]
    # Keep weights exact even for the highly symmetric masks.
    perm_bits = np.array([[1 << pairs.index(tuple(sorted((f[i],f[j])))) for i,j in pairs]
                          for f in permutations(range(t))],dtype=np.uint32)
    result = Counter()
    witnesses = []
    assert not has_p6(A)
    print("intrinsic K",t,"two cops (all openings evade, nonempty ordered openings)",
          game(A,2,F),"three cops",game(A,3,F),flush=True)
    for g in atlas:
        if len(g) != t or not g.number_of_edges():
            continue
        S = sum(1 << pairs.index(tuple(sorted(e))) for e in g.edges)
        images = np.bitwise_or.reduce(perm_bits[:,list(bits(S))],axis=1)
        wt = len(np.unique(images))
        B = [z | ((1 << n) if S >> i & 1 else 0) for i,z in enumerate(A)] + [S]
        H = B[:-1] + [S | (1 << (n+1)),1 << n]
        def record(key):
            result[key,"orbits"] += 1
            result[key,"labeled"] += wt
        record("nonempty")
        if has_p6(H):
            continue
        record("allowed")
        parts = list(comps(A,F^S))
        if any(sum((A[v]&part).bit_count() for v in bits(part))//2 >= part.bit_count()
               for part in parts):
            record("residual contains a cycle")
        if all(copwin(A,part) for part in parts):
            record("w parked + one wins")
            continue
        record("w parked leaves non-cop-win component")
        evade, nonempty = game(B,2,F)
        record("two mobile survive" if evade else "two mobile clear")
        if len(witnesses) < 4 or evade:
            witnesses.append((S,wt,nonempty,evade))
    assert result["nonempty","labeled"] == F
    print("t =",t,"(orbits,labeled masks):",
          {k:(result[k,"orbits"],result[k,"labeled"]) for k in sorted({s[0] for s in result})},
          "examples of non-cop-win residuals (mask,weight,nonempty ordered openings,evade):",
          witnesses[:12],flush=True)
```
