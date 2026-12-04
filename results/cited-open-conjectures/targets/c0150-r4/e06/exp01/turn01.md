```python
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import chain, combinations, combinations_with_replacement, groupby, product
from math import prod
import numpy as np

p = 998244353
N = 5623756

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, min(n, 10) + 1):
        for tail in partitions(n - s, s):
            yield (s,) + tail

children, by_size = [], {}

@cache
def forests(shape):
    groups = [combinations_with_replacement(by_size[s], len(tuple(g)))
              for s, g in groupby(shape)]
    return tuple(tuple(chain.from_iterable(parts)) for parts in product(*groups))

for n in range(1, 12):
    start = len(children)
    for shape in partitions(n - 1):
        children.extend(forests(shape))
    by_size[n] = range(start, len(children))
assert [len(r) for r in by_size.values()] == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)

class Point:
    def __init__(self, q):
        den = [(1 - pow(q, k, p)) % p for k in range(1, 23)]
        self.D = prod(den) % p
        assert self.D != 0
        self.inv = [0] + [pow(x, -1, p) for x in den]
        self.P, self.G = [], []
        for branches in children:
            h = self.h(branches)  # F(z) = z h(z)
            v = self.L(h, 1)
            self.P.append(v)
            self.G.append((v,) + tuple(-x % p for x in h))

    @cache
    def h(self, branches):
        if not branches:
            return (1,)
        return mul(self.h(branches[:-1]), self.G[branches[-1]])

    def L(self, coeff, shift):
        return sum(x*self.inv[i+shift] for i, x in enumerate(coeff)) % p

    def scalar(self, code):
        bic, left, right = code
        if not bic:
            return self.L(mul(self.h(left), self.h(right)), 1)
        a, b = left[0], right[0]
        same = self.L(mul(self.h(children[a]), self.h(children[b])), 2)
        return (self.P[a]*self.P[b] - same) % p

first, second = Point(3), Point(9)
print("D22 at 3,9:", first.D, second.D, flush=True)

def centered(a):
    return (a + p//2) % p - p//2

# Every integer matrix product has at most 22 centered terms per entry.
assert 22*(p//2)**2 < 2**63

@cache
def matrix(shape, bic):
    rows = [first.h(children[c[0]] if bic else c) for c in forests(shape)]
    return centered(np.array(rows, dtype=np.int64))

records = np.empty(N, dtype=np.uint64)
starts, blocks = [], []
raw_end = used = 0

def emit(ls, rs, bic):
    global raw_end, used
    lc, rc = forests(ls), forests(rs)
    A, B = matrix(ls, bic), matrix(rs, bic)
    m, n = len(lc), len(rc)
    base = raw_end
    starts.append(base)
    blocks.append((ls, rs, bic))
    raw_end += m*n
    assert raw_end <= 2**32
    shift = 2 if bic else 1
    J = centered(np.array([[first.inv[i+j+shift] for j in range(B.shape[1])]
                           for i in range(A.shape[1])], dtype=np.int64))
    W = centered(A @ J)
    ordered = ls[-1] == rs[0]
    if ordered:
        last = np.array([c[-1] for c in lc])
        head = np.array([c[0] for c in rc])
    if bic:
        pa = np.array([first.P[c[0]] for c in lc], dtype=np.int64)
        pb = np.array([first.P[c[0]] for c in rc], dtype=np.int64)
    for i in range(0, m, 128):
        j = min(i+128, m)
        v = (W[i:j] @ B.T) % p
        if bic:
            v = (pa[i:j, None]*pb[None, :] - v) % p
        ids = np.arange(base+i*n, base+j*n, dtype=np.uint64).reshape(j-i, n)
        packed = (v.astype(np.uint64) << np.uint64(32)) | ids
        packed = packed[last[i:j, None] <= head[None, :]] if ordered else packed.ravel()
        records[used:used+packed.size] = packed
        used += packed.size

for shape in partitions(21):
    k = min(range(1, len(shape)), key=lambda t: abs(21 - 2*sum(shape[:t])))
    emit(shape[:k], shape[k:], False)
unique_centroid = used
emit((11,), (11,), True)
print("centroid counts:", unique_centroid, used-unique_centroid, "total:", used, flush=True)
assert (unique_centroid, used) == (3926353, N)

def decode(record):
    raw = int(record) & 0xffffffff
    b = bisect_right(starts, raw) - 1
    ls, rs, bic = blocks[b]
    i, j = divmod(raw-starts[b], len(forests(rs)))
    return bic, forests(ls)[i], forests(rs)[j]

def edges(code):
    bic, left, right = code
    ed = []
    vertices = 0
    def grow(branches):
        nonlocal vertices
        v = vertices
        vertices += 1
        for t in branches:
            ed.append((v, grow(children[t])))
        return v
    if bic:
        ed.append((grow(children[left[0]]), grow(children[right[0]])))
    else:
        grow(left + right)
    assert vertices == 22 and len(ed) == 21
    return sorted(ed)

def forest_hist(ed):
    adj = [[] for _ in range(22)]
    for a, b in ed:
        adj[a].append(b)
        adj[b].append(a)
    def visit(v, parent):
        H = {(1, ()): 1}
        for u in adj[v]:
            if u == parent:
                continue
            K, nxt = visit(u, v), Counter()
            for (a, r), x in H.items():
                for (b, s), y in K.items():
                    rest = r+s
                    nxt[a, tuple(sorted(rest+(b,)))] += x*y
                    nxt[a+b, tuple(sorted(rest))] -= x*y
            H = nxt
        return H
    out = Counter()
    for (a, r), x in visit(0, -1).items():
        out[tuple(sorted(r+(a,)))] += x
    return out

def exact_difference(e1, e2):
    H = forest_hist(e1)
    H.subtract(forest_hist(e2))
    # Each forest denominator divides D22; its quotient has degree 253-22.
    D = [1] + [0]*231
    for s in range(1, 23):
        for k in range(231, s-1, -1):
            D[k] -= D[k-s]
    out = [0]*232
    for sizes, x in H.items():
        if x:
            t = D.copy()
            for s in sizes:
                for k in range(s, 232):
                    t[k] += t[k-s]
            for k, y in enumerate(t):
                out[k] += x*y
    return {k:x for k, x in enumerate(out) if x}

records.sort()
res = (records >> np.uint64(32)).astype(np.uint32)
equal_at = np.flatnonzero(res[:-1] == res[1:])
hist, pair_types = Counter(), Counter()
squares, survivors = 1, 0
for _, run in groupby(enumerate(equal_at), key=lambda t: int(t[1])-t[0]):
    positions = [int(x[1]) for x in run]
    i, j = positions[0], positions[-1]+2
    hist[j-i] += 1
    codes = [decode(x) for x in records[i:j]]
    assert all(first.scalar(c) == int(res[i]) for c in codes)
    vals = [second.scalar(c) for c in codes]
    for a, b in combinations(range(len(codes)), 2):
        pair_types[int(codes[a][0])+int(codes[b][0])] += 1
        delta = (vals[a]-vals[b]) % p
        squares = squares*delta*delta % p
        if delta == 0:
            survivors += 1
            def canonical(c):
                return c[0], c[1]+c[2]
            assert canonical(codes[a]) != canonical(codes[b])
            e1, e2 = edges(codes[a]), edges(codes[b])
            poly = exact_difference(e1, e2)
            print("survivor edges:", e1, e2, "D22 difference (degree:coefficient):", poly,
                  "certified counterexample:", not poly, flush=True)

hist[1] = N - sum(k*v for k, v in hist.items())
assert sum(k*(k-1)//2*v for k, v in hist.items()) == sum(pair_types.values())
print("q=3 distinct residues:", sum(hist.values()), "bucket histogram:", dict(sorted(hist.items())))
print("q=3 tied unordered pairs:", sum(pair_types.values()),
      "(unique/unique, cross, double/double):", [pair_types[k] for k in range(3)])
print("q=9 squared-difference product:", squares, "surviving pairs:", survivors)
```
