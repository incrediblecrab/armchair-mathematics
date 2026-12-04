```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

# Test the remaining three-cop components K that are disjointness
# graphs of subsets of pairs on at most seven symbols. A boundary w
# always sees 0. First eliminate w if two mobile cops using K+w clear
# a robber confined to K. Then test whether a maximal remaining mask
# seals K when 0 is released, and whether two mobile cops can clear
# the sealed region. No restriction on the rest of the ambient graph.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    h = 1 << len(A)
    return [s | (h if m >> i & 1 else 0) for i,s in enumerate(A)] + [m]

def bad(A):
    def go(v,left,k):
        if k == 6:
            return True
        return any(go(i,left & ~A[v],k+1) for i in bits(left & A[v]))
    F = (1 << len(A))-1
    return any(go(v,F ^ (1 << v),1) for v in range(len(A)))

def evade(A,R):
    N = np.array([s | (1 << i) for i,s in enumerate(A)],dtype=np.uint32)
    nb = [list(bits(int(s))) for s in N]
    D = np.uint32(R) & ~(N[:,None] | N[None,:])
    while not np.any(D == 0):
        E = np.zeros_like(D)
        for i in bits(R):
            E |= ((D >> i) & 1)*N[i]
        L = np.stack([np.bitwise_and.reduce(E[B],axis=0) for B in nb])
        E = D & np.stack([np.bitwise_and.reduce(L[:,B],axis=1) for B in nb],axis=1)
        if np.array_equal(D,E):
            return True
        D = E
    return False

def rooted_candidates(A):
    n = len(A)
    X = np.arange(1,1 << n,dtype=np.uint32)
    rules = set()
    for a in range(n):
        for b in bits(A[a]):
            for c in bits(A[b] & ~A[a] & ~(1 << a)):
                for d in bits(A[c] & ~A[a] & ~A[b] & ~(1 << a)):
                    rules.add(((1 << a)|(1 << b)|(1 << c)|(1 << d),1 << a))
    for support,only in sorted(rules):
        X = X[(X & support) != only]
    return set(map(int,X))

def run(g,P,A):
    n = len(P); F = (1 << n)-1
    autos = [tuple(P.index(tuple(sorted((f[i],f[j])))) for i,j in P)
             for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    perms = np.array([[1 << j for j in f] for f in autos],dtype=np.uint32)
    def images(m,p):
        return np.bitwise_or.reduce(p[:,list(bits(m))],axis=1)
    left = rooted_candidates(A)
    root_n = len(left)
    legal = hard_n = 0
    hard = {}
    allhard = set()
    while left:
        m = min(left)
        orb = set(map(int,images(m,perms)))
        assert orb <= left
        left -= orb
        H = add(A,m)
        if bad(H):
            continue
        legal += len(orb)
        if evade(H,F):
            hard[m] = orb
            hard_n += len(orb)
            allhard |= orb
    # In a counterexample every actual boundary is individually hard.
    # Choose inclusion-maximal among actual masks, not all legal masks.
    # A same/subset-mask exit cannot be reached from an unguarded K
    # vertex. A nonadjacent incomparable mask would have to pass this
    # exact pair test. Count ordered labelled pairs, not just orbits.
    compatible = 0
    uncleared = 0
    samples = []
    for m,O in hard.items():
        stab = perms[images(m,perms)==m]
        remaining = {s for s in allhard if m & ~s and s & ~m}
        while remaining:
            s = min(remaining)
            orb = set(map(int,images(s,stab)))
            assert orb <= remaining
            remaining -= orb
            if not bad(add(add(add(A,m),s),3 << n)):
                compatible += len(O)*len(orb)
                if len(samples) < 3:
                    samples.append((m,s))
        if evade(add(A,m),F^m):
            uncleared += len(O)
    return (len(P),root_n,legal,len(hard),hard_n,compatible,uncleared,samples)

summary = Counter()
for g in nx.graph_atlas_g():
    t = len(g)
    if t<5 or min(dict(g.degree()).values())==0:
        continue
    P = sorted(tuple(sorted(e)) for e in g.edges)
    A = [sum(1 << j for j,s in enumerate(P) if set(s).isdisjoint(q)) for q in P]
    F = (1 << len(A))-1
    seen = 1
    while True:
        z = seen
        for i in bits(seen):
            z |= A[i]
        if z == seen:
            break
        seen = z
    if seen != F or not evade(A,F):
        continue
    assert not bad(A)
    row = run(g,P,A)
    missing = [e for e in combinations(range(t),2) if e not in P]
    print("symbols, missing symbol-pairs:",t,missing,
          "n,rooted,legal,hardOrbits,hardMasks,nonadjacentIncomparablePairs,"
          "unclearedWhenSealed,examples:",row,flush=True)
    summary[t, "excluded" if row[5]==row[6]==0 else "unresolved"] += 1
print("hard-component census:",sorted(summary.items()))
```
