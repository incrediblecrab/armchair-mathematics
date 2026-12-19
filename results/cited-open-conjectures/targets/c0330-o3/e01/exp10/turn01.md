```python
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

K = 7
AK = {3: 3, 4: 4, 5: 5, 6: 10, 7: 14}
weights = [w for w in product(range(1, 7), repeat=5)
           if sum(w) <= 10 and w[1:] <= w[:0:-1]]

def runs(mask):
    return tuple(sorted((len(r) for r in bin(mask)[2:].split("0") if r),
                        reverse=True))

patterns = {runs(mask) for mask in range(1 << K)}

def component(w):
    bag = [i for i, size in enumerate(w) for _ in range(size)]
    n = len(bag)
    C = [0] * n
    reps = {}
    for x in range(n):
        for y in range(x):
            i, j = sorted((bag[x], bag[y]))
            if (i == j == 0) or j-i in (1, 4):
                C[x] |= 1 << y
                C[y] |= 1 << x
                reps.setdefault((i, j), (x, y))
    e = sum(d.bit_count() for d in C) // 2
    assert e == comb(w[0], 2) + sum(w[i]*w[(i+1) % 5] for i in range(5))
    return C, reps, e

def local_table(C):
    n = len(C)
    full = (1 << n) - 1
    G = [full ^ ((1 << x) | C[x]) for x in range(n)]
    alpha = [0] * (full+1)
    pool = [full] * (full+1)
    ends = [0] * (full+1)
    bysize = [[] for _ in range(K+1)]
    bysize[0].append(0)
    for u in range(1, full+1):
        bit = u & -u
        x = bit.bit_length()-1
        tail = u ^ bit
        alpha[u] = max(alpha[tail], 1 + alpha[tail & G[x]])
        pool[u] = pool[tail] & G[x]
        size = u.bit_count()
        if size > K:
            continue
        bysize[size].append(u)
        if size == 1:
            ends[u] = bit
        else:
            t = u
            while t:
                b = t & -t
                t ^= b
                if ends[u ^ b] & G[b.bit_length()-1]:
                    ends[u] |= b

    @lru_cache(None)
    def pack(u, lengths):
        if not lengths:
            return u == 0
        if len(lengths) == 1:
            return bool(ends[u])
        r = lengths[0]
        if r == 1:
            return True
        t = u
        while t:
            if t.bit_count() == r and ends[t] and pack(u ^ t, lengths[1:]):
                return True
            t = (t-1) & u
        return False

    score = [alpha[p] for p in pool]
    for layer in bysize:
        layer.sort(key=score.__getitem__, reverse=True)
    table = {p: next((score[u] for u in bysize[sum(p)] if pack(u, p)), -1000)
             for p in patterns}
    return [table[runs(mask)] for mask in range(1 << K)]

base, changed, labels, edges = [], [], [], []
for w in weights:
    C, reps, e = component(w)
    base.append(local_table(C))
    ds = []
    for x, y in reps.values():
        D = C.copy()
        D[x] ^= 1 << y
        D[y] ^= 1 << x
        ds.append(local_table(D))
    changed.append(np.asarray(ds, dtype=np.int16))
    labels.append(list(reps))
    edges.append(e)

base = np.asarray(base, dtype=np.int16)
orders = np.array([sum(w) for w in weights])
N = orders[:, None] + orders
edges = np.array(edges)
E = edges[:, None] + edges
tri = np.triu(np.ones(N.shape, dtype=bool))

def path_sat(k, m):
    if k == 3:
        return m//2
    if k == 4:
        return np.where(m % 2, (m+3)//2, m//2)
    if k == 5:
        return (5*m+1)//6
    return m-m//AK[k]

print("reflection-reduced weight tuples:", len(weights),
      "unordered pairs with repetition:", int(tri.sum()), flush=True)
print("k | admissible (pair,s) | free and strictly cheaper | saturated | saturated and strictly cheaper",
      flush=True)
for k, ak in AK.items():
    L = 1 << k
    other = base[:, :L][:, ::-1]
    before = np.empty(N.shape, dtype=np.int16)
    one_side = np.empty_like(before)
    for i, ds in enumerate(changed):
        before[i] = (base[i, :L] + other).max(axis=1)
        one_side[i] = np.minimum.reduce([(d[:L] + other).max(axis=1) for d in ds])
    after = np.minimum(one_side, one_side.T)
    assert np.all(after >= before)
    counts = np.zeros(4, dtype=int)
    best = None
    for s in range(4, int(N.max())-ak+1):
        m = N-s
        valid = tri & (m >= ak)
        free = valid & (before < s)
        sat = free & (after >= s)
        gap = m*(m-1)//2 - path_sat(k, m) - E
        cheap = gap < 0
        counts += [valid.sum(), (free & cheap).sum(), sat.sum(), (sat & cheap).sum()]
        if sat.any():
            ij = np.unravel_index(np.argmin(np.where(sat, gap, 10**6)), gap.shape)
            i, j = map(int, ij)
            record = (int(gap[ij]), s, i, j)
            if best is None or record < best:
                best = record
    print(k, *map(int, counts), sep=" | ", flush=True)
    if best is not None:
        gap, s, i, j = best
        values = lambda i, j: [(edge, int((d[:L] + other[j]).max()))
                                for edge, d in zip(labels[i], changed[i])]
        print("  closest saturated:", weights[i], weights[j], "s,n,host_edges,gap =",
              (s, int(N[i,j]), comb(int(N[i,j]), 2)-int(E[i,j]), gap),
              "center before =", int(before[i,j]), "after by bag pair =",
              values(i,j), values(j,i), flush=True)
```
