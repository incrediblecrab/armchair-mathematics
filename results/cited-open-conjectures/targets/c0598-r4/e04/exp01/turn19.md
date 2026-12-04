```python
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import or_
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def prism(h, masks, z):
    # H, then a clique B with z hole-missing members, then a clique R.
    # Between B and R there is precisely the matching b_i r_i.
    t = z + len(masks)
    A = [0] * (h + 2*t)
    def join(u, v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    for i in range(h):
        join(i, (i+1) % h)
    for i, j in combinations(range(t), 2):
        join(h+i, h+j)
        join(h+t+i, h+t+j)
    for i, m in enumerate((0,)*z + masks):
        join(h+i, h+t+i)
        for v in bits(m):
            join(h+i, v)
    return tuple(A)

def first_p6(A):
    def go(p, used, blocked):
        if len(p) == 6:
            return p
        for w in bits(A[p[-1]] & ~(used | blocked)):
            ans = go(p+(w,), used | (1 << w), blocked | A[p[-1]])
            if ans is not None:
                return ans
    for i in range(len(A)):
        ans = go((i,), 1 << i, 0)
        if ans is not None:
            return ans

def path6_sets(A):
    count = 0
    for U in combinations(range(len(A)), 6):
        m = sum(1 << i for i in U)
        if sorted((A[i] & m).bit_count() for i in U) != [1,1,2,2,2,2]:
            continue
        seen = 1 << U[0]
        for _ in range(5):
            seen |= reduce(or_, (A[i] & m for i in bits(seen)), 0)
        count += seen == m
    return count

def covers(h):
    H = (1 << h) - 1
    # r_j,r_i,b_i,hit,miss,miss would be an induced P6, so discarding
    # nonempty masks with consecutive misses loses no prism in this family.
    pool = [m for m in range(1, H+1)
            if all((m >> i | m >> ((i+1) % h)) & 1 for i in range(h))]
    sym = [tuple(sum(1 << ((s*i+d) % h) for i in bits(m)) for m in range(H+1))
           for d in range(h) for s in (-1, 1)]
    for q in range(1, h+1):
        for c in combinations(pool, q):
            if reduce(or_, c) != H:
                continue
            if any(reduce(or_, c[:j]+c[j+1:], 0) == H for j in range(q)):
                continue
            if all(c <= tuple(sorted(p[m] for m in c)) for p in sym):
                yield c

def game(A, V, k):
    n = len(A)
    V = list(V)
    D = np.array([a | (1 << i) for i, a in enumerate(A)], dtype=np.uint64)
    moves = [[j for j, v in enumerate(V) if int(D[u]) >> v & 1] for u in V]
    W = np.full((len(V),)*k, (1 << n)-1, dtype=np.uint64)
    mesh = np.indices(W.shape)
    keep = np.ones(W.shape, dtype=bool)
    for i in range(k):
        shp = [1]*k
        shp[i] = len(V)
        W &= ~D[V].reshape(shp)
        if i:
            keep &= mesh[i-1] <= mesh[i]
    hist = []
    while True:
        counts = Counter(map(int, W[keep]))
        hist.append((sum(x.bit_count()*a for x, a in counts.items()), counts[0],
                     min(x.bit_count() for x in counts)))
        P = np.zeros_like(W)
        for i in range(n):
            P |= np.where((W >> np.uint64(i)) & np.uint64(1), D[i], np.uint64(0))
        for axis in range(k):
            Q = np.empty_like(P)
            for i, dest in enumerate(moves):
                sl = [slice(None)]*k
                sl[axis] = i
                Q[tuple(sl)] = np.bitwise_and.reduce(np.take(P, dest, axis=axis), axis=axis)
            P = Q
        T = W & P
        if np.array_equal(T, W):
            return hist
        W = T

for h in (4, 5, 6):
    hist = Counter()
    viable = []
    for c in covers(h):
        # Any P6 uses at most two B and two R vertices, hence at most
        # four distinct indices from the exchangeable hole-missing pairs.
        # Testing z=4 covers every z>=2, by deleting or relabeling indices.
        X = prism(h, c, 4)
        ok = first_p6(X) is None
        hist[len(c), ok] += 1
        if ok:
            viable.append(c)
    print("C", h, "minimal hole-cover orbits by (size, P6-free for every z>=2):",
          dict(sorted(hist.items())), flush=True)
    if not viable:
        continue
    c = min(viable, key=lambda a: (-len(a), sum(m.bit_count() for m in a), a))
    z = max(2, 4-len(c))
    A = prism(h, c, z)
    t = z+len(c)
    B = ((1 << t)-1) << h
    assert all(a & B for a in A)
    assert all(A[h+t+i] & B == 1 << (h+i) for i in range(t))
    count = path6_sets(A)
    assert count == 0
    print(" explicit witness: hole masks", c, "hole-missing pairs", z, "|B|", t,
          "vertices", len(A), "induced P6 six-sets", count)
    for label, V, k in (("ordinary one", range(len(A)), 1),
                        ("ordinary two", range(len(A)), 2),
                        ("ordinary three", range(len(A)), 3),
                        ("three confined to H+B", range(h+t), 3)):
        ranks = game(A, V, k)
        print(" ", label, "(safe states, winning initial multisets, minimum safe robbers)",
              ranks, flush=True)
```
