```python
# Rebuild the Petersen-containing part of the order-13 residual catalog
# from scratch, rather than assuming that a list from an earlier run exists.
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache, reduce
from collections import Counter, defaultdict
from operator import or_
import networkx as nx
import zlib, base64

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, m):
    b = 1 << len(A)
    return tuple(a | (b if m >> i & 1 else 0) for i,a in enumerate(A)) + (m,)

def p6(A):
    def ext(v, free, need):
        ch = A[v] & free
        if need == 1:
            return bool(ch)
        free &= ~A[v]
        while ch:
            b = ch & -ch
            if ext(b.bit_length()-1, free, need-1):
                return True
            ch ^= b
        return False
    full = (1 << len(A)) - 1
    return any(ext(i, full ^ (1 << i), 5) for i in range(len(A)))

def connected(A):
    seen = frontier = 1
    while frontier:
        frontier = reduce(or_, (A[i] for i in bits(frontier)), 0) & ~seen
        seen |= frontier
    return seen == (1 << len(A)) - 1

def two_resistant(A):
    n = len(A)
    full = (1 << n) - 1
    N = [a | 1 << i for i,a in enumerate(A)]
    C = list(combinations_with_replacement(range(n), 2))
    W = [full & ~(N[i] | N[j]) for i,j in C]
    if not all(W):
        return False
    ids = {c:t for t,c in enumerate(C)}
    row = [[ids[min(x,y),max(x,y)] for x in bits(N[i]) for y in bits(N[j])]
           for i,j in C]
    @lru_cache(None)
    def near(m):
        return reduce(or_, (N[i] for i in bits(m)), 0)
    while True:
        reply = [near(w) for w in W]
        new = []
        for w,ds in zip(W,row):
            for d in ds:
                w &= reply[d]
                if not w:
                    return False
            new.append(w)
        if new == W:
            return True
        W = new

P = tuple(combinations(range(5), 2))
base = tuple(sum(1 << j for j,q in enumerate(P) if not set(p)&set(q)) for p in P)
assert two_resistant(base) and not p6(base)
good = [m for m in range(1024) if m.bit_count() <= 7 and not p6(add(base,m))]
S5 = [[P.index(tuple(sorted((s[a],s[b])))) for a,b in P] for s in permutations(range(5))]
im = {m:tuple(sum(1 << perm[i] for i in bits(m)) for perm in S5) for m in good}
lo = {m:min(im[m]) for m in good}
print("Single-extra-vertex masks of degree <=7, including empty:",len(good),
      "orbits:",len(set(lo.values())),flush=True)

@lru_cache(None)
def edgeopts(x,y):
    B = add(base,x)
    return tuple(e for e in (0,1)
                 if max(x.bit_count(),y.bit_count())+e <= 7
                 and not p6(add(B,y | e << 10)))

reps = defaultdict(list)
stats = Counter()
for x in sorted(set(lo.values())):
    domain = [m for m in good if lo[m] >= x]
    sx = [i for i in range(120) if im[x][i] == x]
    for y in domain:
        if min(im[y][i] for i in sx) != y or not edgeopts(x,y):
            continue
        sxy = [i for i in sx if im[y][i] == y]
        for w in domain:
            if w < y or any(im[w][i] < w for i in sxy):
                continue
            if not edgeopts(x,w) or not edgeopts(y,w):
                continue
            key = (x,y,w)
            if any(tuple(sorted(t)) < key for t in zip(im[x],im[y],im[w])):
                continue
            for xy,xw,yw in product(edgeopts(x,y),edgeopts(x,w),edgeopts(y,w)):
                if max(x.bit_count()+xy+xw,y.bit_count()+xy+yw,w.bit_count()+xw+yw)>7:
                    continue
                A = add(add(add(base,x), y | xy << 10), w | xw << 10 | yw << 11)
                if not connected(A) or p6(A):
                    continue
                stats["connected P6-free marked-core templates before final isomorphism"] += 1
                if not two_resistant(A):
                    continue
                G = nx.Graph()
                G.add_nodes_from(range(13))
                G.add_edges_from((i,j) for i in range(13) for j in bits(A[i]) if j>i)
                deg = tuple(sorted(d for _,d in G.degree()))
                if not any(nx.is_isomorphic(G,F) for F in reps[deg]):
                    reps[deg].append(G)

graphs = [G for L in reps.values() for G in L]
enc = sorted(nx.to_graph6_bytes(G,header=False).strip() for G in graphs)
print(dict(stats))
print("Unmarked two-cop-resistant residual classes containing Petersen, by Delta:",
      sorted(Counter(max(d for _,d in G.degree()) for G in graphs).items()))
print("Residual graph6 lines compressed with zlib/base85:",
      base64.b85encode(zlib.compress(b'\n'.join(enc),9)).decode())

# Scan all 8192 footprints. Test actual induced subgraphs, not a sufficient
# cop-win filter: these counts distinguish P6 obstructions from game prunes.
hist = Counter()
for G in graphs:
    A = tuple(sum(1 << j for j in G[i]) for i in range(13))
    saturated = sum(1 << i for i,a in enumerate(A) if a.bit_count()==7)
    seeds, small = [], []
    # Precompute which masks give g,z,a,b,c,d, with a,b,c,d in H.
    rooted = [[] for _ in A]
    for a in range(13):
        for b in bits(A[a]):
            for c in bits(A[b] & ~A[a] & ~(1<<a)):
                for d in bits(A[c] & ~(A[a]|A[b]) & ~(1<<b)):
                    rooted[a].append((1<<b)|(1<<c)|(1<<d))
    for T in range(8192):
        if T & saturated or T.bit_count()>5:
            continue
        if any(not (T & tail) for a in bits(T) for tail in rooted[a]):
            continue
        B = add(A,T)                     # z=13
        B = add(B,1<<13)                 # g=14
        if p6(B):
            continue
        if 0 < T.bit_count() <= 4:
            small.append(T)
        B = add(B,1<<13)                 # u=15
        B = add(B,1<<15)                 # v=16
        if not p6(B):
            seeds.append(T)
    assert 0 in seeds
    hist[len(seeds)-1,len(small)] += 1
print("Histogram (nonempty distinguishing types, nonempty size<=4 g-z-H types):",
      sorted(hist.items()))
# If both seeds x,y have empty footprints, every nonempty z must see at
# least one of {u,x} and at least one of {v,y}: otherwise, for a crossing
# edge ab of (T,H-T), u,x,g,z,a,b or v,y,g,z,a,b is an induced P6.
# Together with g this leaves room for at most four H-neighbors.
```
