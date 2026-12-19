```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def kneser(t):
    pairs = list(combinations(range(t), 2))
    A = [sum(1 << j for j, r in enumerate(pairs) if set(q).isdisjoint(r))
         for q in pairs]
    return pairs, A

def paths(A, k):
    full = (1 << len(A)) - 1
    def grow(v, left, n):
        if n == k:
            return 1
        return sum(grow(y, left & ~A[v], n+1) for y in bits(left & A[v]))
    count = sum(grow(v, full ^ (1 << v), 1) for v in range(len(A)))
    assert not count % 2
    return count // 2

# T = pairs missed by a boundary vertex w adjacent to 0. A P4 in K
# ordered outside T, inside T, inside T, inside T gives 0-w-P4.
# Compute *all* resulting closure implications on five symbols.
pairs, A = kneser(5)
rules = set()
for a in range(10):
    for b in bits(A[a]):
        for c in bits(A[b] & ~A[a] & ~(1 << a)):
            for d in bits(A[c] & ~A[b] & ~A[a] & ~(1 << a)):
                rules.add(((1 << b) | (1 << c) | (1 << d), 1 << a))

def trace(m):
    seq = [m]
    while True:
        q = m
        for req, forced in rules:
            if req & m == req:
                q |= forced
        if q == m:
            return seq
        seq.append(q)
        m = q

traces = Counter()
for req in {r for r, _ in rules}:
    seq = trace(req)
    assert seq[-1] == 1023
    traces[tuple(m.bit_count() for m in seq)] += 1
print("five-symbol implications:", len(rules), "distinct-premise closure traces:", traces)

def full_on_support(T, pairs):
    U = {v for i in bits(T) for v in pairs[i]}
    return T.bit_count() == len(U)*(len(U)-1)//2

def p3(A,T):
    for y in bits(T):
        for x,z in combinations(bits(T & A[y]), 2):
            if not (A[x] >> z & 1):
                return True
    return False

# Compare rooted P6 rejection to the structural dichotomy independently:
# either K[T] is a disjoint union of cliques, or T is all pairs on U.
# In the second case any transversal of two disjoint T-pairs lies in T.
atlas = nx.graph_atlas_g()
for t in (5,6,7):
    pairs, A = kneser(t)
    F = (1 << len(pairs))-1
    counts = Counter()
    for g in atlas:
        if len(g) != t:
            continue
        T = sum(1 << i for i,(x,y) in enumerate(pairs) if g.has_edge(x,y))
        bad = any(
            True for s in bits(F ^ T) for a in bits(T & A[s])
            for b in bits(T & A[a] & ~A[s])
            if T & A[b] & ~A[a] & ~A[s] & ~(1 << a)
        )
        cluster = not p3(A,T)
        clique = full_on_support(T,pairs)
        assert not bad or not clique
        if not bad:
            assert cluster or clique
            counts["cluster" if cluster else "clique on support with P3"] += 1
            if not cluster:
                for i in bits(T):
                    for j in bits(A[i] & T):
                        transversals = F & ~(A[i] | A[j] | (1 << i) | (1 << j))
                        assert not (transversals & ~T)
        else:
            counts["rooted P6"] += 1
    print("t",t,"all boundary-mask orbits, including empty/full:",dict(counts))

# Try a finite completion realizing all the individually difficult
# single-symbol boundary masks together. Vertices are pairs, one w_i
# per symbol, and 0*. Edges: disjoint pairs, incidence w_i--pair,
# and 0*--w_i. The w_i are independent.
def game(A,d):
    n = len(A)
    assert n <= 63
    N = np.array([a | (1 << i) for i,a in enumerate(A)],dtype=np.uint64)
    nb = [list(bits(int(x))) for x in N]
    D = np.full((n,)*d,(1 << n)-1,dtype=np.uint64)
    for i in range(d):
        sh = [1]*d
        sh[i] = n
        D &= ~N.reshape(sh)
    reps = tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n),d)))
    history = []
    while True:
        v = D[reps]
        history.append((sum(int(x).bit_count() for x in v),int(np.count_nonzero(v))))
        E = np.zeros_like(D)
        for j in range(n):
            E |= ((D >> j) & np.uint64(1))*N[j]
        for i in range(d):
            slab = np.moveaxis(E,i,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(slab[l],axis=0) for l in nb]),0,i)
        E &= D
        if np.array_equal(D,E):
            return history
        D = E

for t in (5,6,7,8):
    pairs,A = kneser(t)
    n = len(A)
    root = n+t
    G = A[:] + [0]*(t+1)
    def edge(i,j):
        G[i] |= 1 << j
        G[j] |= 1 << i
    for i in range(t):
        edge(n+i,root)
    for j,(a,b) in enumerate(pairs):
        edge(n+a,j)
        edge(n+b,j)
    C = [root,n,pairs.index((0,2)),pairs.index((3,4)),pairs.index((1,2)),n+1]
    assert all(bool(G[C[i]] >> C[j] & 1) == ((j-i) in (1,5))
               for i,j in combinations(range(6),2))
    print("joint-star completion t,n,m,P5,P6:",t,len(G),
          sum(s.bit_count() for s in G)//2,paths(G,5),paths(G,6),flush=True)
    for d in (2,3):
        print("unrestricted",d,"(safe states, nonempty unordered openings):",
              game(G,d),flush=True)
```
