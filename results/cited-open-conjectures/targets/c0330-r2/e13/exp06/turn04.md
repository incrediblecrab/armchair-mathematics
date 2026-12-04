```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

# Seven shared vertices, hence a 15-vertex core and three outsiders.
def edge(u, v):
    return min(u, v), max(u, v)

def target(C, P):
    return set(combinations(sorted(C), 2)) | {edge(c, p) for c in C for p in P} | {
        edge(p, q) for p, q in zip(P, P[1:])}

def mask(S):
    return sum(1 << v for v in S)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

V = tuple(range(15))
ALL = (1 << 15)-1
A = target(range(4), range(4, 11))
pairs = tuple(combinations(V, 2))
stats = Counter()

# Any seven vertices of H span at most 20 edges. Thus the discretionary
# budget is <=16. If an outsider has <=3 core neighbors, EVERY core vertex
# must touch some outsider: an untouched vertex cannot have four common
# neighbors with this outsider. This costs >=15 links plus >=2 outsider
# edges (delta>=5). Hence each outsider has >=4 core neighbors. At least
# 14 discretionary edges are needed; and every outsider has degree <=8
# since the other two use >=8 links. No outsider can center even after +e.
def placements():
    for c in range(4):
        for P in combinations(range(4, 11), 6-c):
            if P > tuple(sorted(14-v for v in P)):
                continue
            I = tuple(range(1, c+1)) + P
            if len({e for e in A if set(e) <= set((0,)+I)}) < 18:
                continue
            for b in range(5):
                if 21 - (6-b)*(5-b)//2 < 18:
                    continue
                for SC in combinations(I, b):
                    J = tuple(v for v in I if v not in SC)
                    for slots in permutations(range(1, 7), len(J)):
                        new = iter(range(11, 15))
                        C = SC + tuple(next(new) for _ in range(4-b))
                        D = dict(zip(slots, J))
                        Q = (0,) + tuple(D[p] if p in D else next(new) for p in range(1, 7))
                        yield C, Q

# A bit in a link-family integer is indexed by a 15-bit neighborhood.
nlinks = 1 << 15
single = [int.from_bytes(bytes(sum(((8*j+k)>>u & 1) << k for k in range(8))
                               for j in range(nlinks//8)), "little") for u in V]
sizes = [int.from_bytes(bytes(sum(int((8*j+k).bit_count() == d) << k for k in range(8))
                              for j in range(nlinks//8)), "little") for d in range(9)]

@lru_cache(None)
def supersets(m):
    if not m:
        return (1 << nlinks)-1
    b = m & -m
    return single[b.bit_length()-1] & supersets(m ^ b)

@lru_cache(None)
def projected(adj, budget):
    # For a cross repair zw, z must be a path vertex. The center clique C
    # already exists in the core. Even granting all three outsiders as path
    # vertices, C needs >=4 common core neighbors. If w centers, z must see
    # C-w; if w is on the path, z must see C and w must be common to C.
    options = single[:]
    has_center = 0
    hi = tuple(i for i in V if adj[i].bit_count()+3 >= 10)
    for C in combinations(hi, 4):
        cm = mask(C)
        if any((adj[u] | (1 << u)) & cm != cm for u in C):
            continue
        W = ALL
        for u in C:
            W &= adj[u]
        if W.bit_count() < 4:
            continue
        has_center |= supersets(cm)
        for u in C:
            options[u] |= supersets(cm ^ (1 << u))
        for u in bits(W):
            options[u] |= supersets(cm)
    good = supersets(0)
    for f in options:
        good &= f
    # Outside-edge graphs on three vertices up to isomorphism. If an
    # outsider has an outsider nonneighbor, its link must contain a usable
    # center clique. Links of different outsiders are relaxed independently.
    for degs in ((0,0,0), (1,1,0), (1,2,1), (2,2,2)):
        cost = sum(degs)//2
        for a in degs:
            f = good if a == 2 else good & has_center
            cost += next((d for d in range(max(4,5-a), 9) if f & sizes[d]), 99)
        if cost <= budget:
            return True
    return False

# Canonicalize permutations of the three non-x A-centers once per planted
# placement. Path reversal was already reduced above. Cache identical cores.
perms = [dict(zip(range(1,4), p)) for p in permutations(range(1,4))]
seen = set()
examples = []
for C,Q in placements():
    B = target(C,Q)
    t = len(A & B)
    if t < 18:
        continue
    stats[t, "placements"] += 1
    key = min((tuple(sorted(m.get(v,v) for v in C)), tuple(m.get(v,v) for v in Q))
              for m in perms)
    if key in seen:
        continue
    seen.add(key)
    stats[t, "representatives"] += 1
    U = A | B
    adj = [0]*15
    for u,v in U:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    holes = [e for e in pairs if e not in U]
    passed = False
    for j in range(t-17):
        for F in combinations(holes, j):
            for u,v in F:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            stats[t, "intact_cores"] += 1
            if projected(tuple(adj), t-4-j):
                stats[t, "intact_cores_passing"] += 1
                passed = True
                if len(examples) < 3:
                    examples.append((C,Q,F,t))
            for u,v in F:
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
    stats[t, "reps_passing"] += int(passed)
for t in range(18,21):
    print(t, {k:stats[t,k] for k in ("placements","representatives","intact_cores",
                                     "intact_cores_passing","reps_passing")})
print("relaxed examples:", examples)
```
