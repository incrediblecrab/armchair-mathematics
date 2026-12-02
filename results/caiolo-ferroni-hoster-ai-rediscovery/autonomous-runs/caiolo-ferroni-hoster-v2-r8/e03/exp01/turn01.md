```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, gcd, prod
import networkx as nx
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

x = sp.Symbol("x")
atlas = nx.graph_atlas_g()

def edges(n):
    return [(u, v) for v in range(n) for u in range(v)]

def bits(g):
    while g:
        b = g & -g
        yield b
        g ^= b

def atlas_index(n):
    E = edges(n)
    idx = {e:i for i,e in enumerate(E)}
    perms = list(permutations(range(n)))
    images = np.array([
        [1 << idx[tuple(sorted((p[u], p[v])))] for p in perms] for u,v in E
    ], dtype=np.uint32)
    lookup = np.full(1 << len(E), 65535, dtype=np.uint16)
    reps = []
    for G in atlas:
        if len(G) != n:
            continue
        pos = [idx[tuple(sorted(e))] for e in G.edges()]
        orbit = np.zeros(len(perms), dtype=np.uint32)
        for i in pos:
            orbit |= images[i]
        assert lookup[orbit[0]] == 65535
        lookup[orbit] = len(reps)
        reps.append(sum(1 << i for i in pos))
    assert np.all(lookup != 65535)
    return reps, lookup

def partitions(n, lo=1):
    if not n:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

def burnside(n):
    total = 0
    for p in partitions(n):
        mult = Counter(p)
        perms = factorial(n) // prod(k**v * factorial(v) for k,v in mult.items())
        edge_orbits = sum(k//2 for k in p) + sum(
            gcd(k,h) for j,k in enumerate(p) for h in p[:j])
        total += perms << edge_orbits
    assert total % factorial(n) == 0
    return total // factorial(n)

def eight_index():
    reps7, id7 = atlas_index(7)
    E = edges(8)
    idx7 = {e:i for i,e in enumerate(edges(7))}
    tables = []
    for v in range(8):
        image = [
            0 if v in (a,b) else 1 << idx7[(a-int(a>v), b-int(b>v))]
            for a,b in E
        ]
        pair = []
        for offset in (0,14):
            t = np.zeros(1 << 14, dtype=np.uint32)
            for k in range(14):
                s = 1 << k
                t[s:2*s] = t[:s] | image[offset+k]
            pair.append(t)
        tables.append(pair)

    def deck(masks):
        a, b = masks & 16383, masks >> 14
        cards = np.stack([id7[lo[a] | hi[b]] for lo,hi in tables], axis=1)
        cards.sort(axis=1)
        return np.ascontiguousarray(cards).view("V16").reshape(-1)

    # Every eight-vertex graph occurs: remove vertex 7, then restore its neighbors.
    candidates = (np.array(reps7, dtype=np.uint32)[None,:] |
                  (np.arange(128, dtype=np.uint32)[:,None] << 21)).ravel()
    keys, first = np.unique(deck(candidates), return_index=True)
    # This proves deck classification is exact here without assuming reconstruction.
    assert len(keys) == burnside(8) == 12346

    def classify(masks):
        d = deck(masks)
        i = np.searchsorted(keys, d)
        assert np.all(keys[i] == d)
        return i

    return list(map(int, candidates[first])), classify

@lru_cache(None)
def sturm(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ).sqf_part()
    chain = [p]
    if p.degree():
        chain.append(p.diff().primitive()[1])
    while len(chain) >= 2 and chain[-1].degree():
        b = chain[-1]
        # Positive leading coefficient makes prem a positive multiple of rem.
        b = b if b.LC() > 0 else -b
        t = -chain[-2].prem(b)
        assert not t.is_zero
        chain.append(t.primitive()[1])
    def variations(vals):
        s = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(a != b for a,b in zip(s, s[1:]))
    left = variations([(-1)**p.degree() * p.LC() for p in chain])
    zero = variations([p.TC() for p in chain])
    return int(chain[0].degree()), left, zero

def gamma(h):
    d = len(h)-1
    a = []
    for k in range(d//2 + 1):
        a.append(h[k] - sum(v*comb(d-2*j,k-j) for j,v in enumerate(a)))
    return tuple(a)

def search(n, reps, classify):
    E = edges(n)
    N = len(reps)
    mmax = len(E)
    levels = [[] for _ in range(mmax+1)]
    local = np.empty(N, dtype=np.int32)
    rank = [0]*N
    support = [0]*N
    for i,g in enumerate(reps):
        m = g.bit_count()
        local[i] = len(levels[m])
        levels[m].append(i)
        parent = list(range(n))
        def find(a):
            while parent[a] != a:
                a = parent[a]
            return a
        forest = active = 0
        for bit in bits(g):
            u,v = E[bit.bit_length()-1]
            active |= (1 << u) | (1 << v)
            u,v = find(u),find(v)
            if u != v:
                parent[u] = v
                forest += 1
        rank[i] = m - forest
        support[i] = active.bit_count()

    levels = [np.asarray(L, dtype=np.int32) for L in levels]
    rr = np.asarray(rank)
    good = np.zeros(N, dtype=bool)
    good[levels[0]] = True
    D = [None]
    for m,L in enumerate(levels[1:], 1):
        raw = np.fromiter((reps[i]^b for i in L for b in bits(reps[i])),
                          dtype=np.uint32, count=len(L)*m)
        child = classify(raw).reshape(len(L), m)
        good[L] = np.all(rr[child] == rr[L,None]-1, axis=1)
        D.append(csr_matrix(
            (np.ones(len(raw), dtype=np.int64),
             (local[child.ravel()], np.repeat(np.arange(len(L)), m))),
            shape=(len(levels[m-1]),len(L))))

    width = 192
    B = 1 << width
    Q = [(-1)**d * ((B**(d+1)-1)//(B-1)) for d in range(max(rank)+1)]
    packed = [0]*N
    H = {}
    empty = int(levels[0][0])
    H[empty] = (1,)
    packed[empty] = 1
    maxnorm = 1
    ranks = Counter({0:1})
    supports = Counter({0:1})
    repeated = 0

    for m,L in enumerate(levels[1:], 1):
        # Bound each coefficient in the signed recurrence before decoding at B.
        assert (1 << m)*maxnorm + 1 < B//2
        for pos in np.flatnonzero(good[L]):
            i = int(L[pos])
            r = rank[i]
            byrank = [0]*r
            counts = np.zeros(len(L), dtype=np.int64)
            counts[pos] = 1
            for k in range(m,0,-1):
                j = m-k+1
                counts = D[k] @ counts
                # Normalize at every depth: cumulative divisor is j!.
                assert np.all(counts % j == 0)
                counts //= j
                assert int(counts.sum()) == comb(m,j)
                prev = levels[k-1]
                for t in np.flatnonzero((counts != 0) & good[prev]):
                    f = int(prev[t])
                    byrank[rank[f]] += int(counts[t])*packed[f]

            v = (-B)**r - sum(Q[r-s]*a for s,a in enumerate(byrank))
            packed[i] = v
            h = tuple((v >> (width*j)) & (B-1) for j in range(r))
            assert v >> (width*r) == 0 and max(h) < B//2
            assert h[0] > 0 and h == h[::-1]
            H[i] = h
            maxnorm = max(maxnorm,sum(h))
            deg, left, zero = sturm(h)
            if left-zero != deg:
                print("CANDIDATE", [E[b.bit_length()-1] for b in bits(reps[i])],
                      "rank", r, "H ascending", h, "Sturm", (deg,left,zero), flush=True)
                return False
            repeated += deg < len(h)-1
            ranks[r] += 1
            supports[support[i]] += 1

    for v in ([6] if n == 6 else [6,7,8]):
        mask = (1 << comb(v,2))-1
        i = int(classify(np.array([mask], dtype=np.uint32))[0])
        h = H[i]
        print("K"+str(v), "rank", rank[i], "H ascending", h, "Gamma", gamma(h),
              "Sturm (square-free degree,V(-inf),V(0))", sturm(h), flush=True)
    print("n =", n, "graph types", N, "bridgeless", len(H),
          "distinct H", len(set(H.values())), "repeated-root cases", repeated,
          "counts by nonisolated vertices", sorted(supports.items()),
          "counts by rank", sorted(ranks.items()), flush=True)
    return True

reps6, id6 = atlas_index(6)
if search(6, reps6, lambda a: id6[a]):
    reps8, id8 = eight_index()
    search(8, reps8, id8)
```
