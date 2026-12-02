```python
import math
import tempfile
from collections import Counter, defaultdict
from contextlib import ExitStack
from itertools import combinations, combinations_with_replacement, groupby
import numpy as np

p = 998244353
P = np.uint64(p)
qs = (3, 9)
N = 24
W, D = [], []
for q in qs:
    factors = [(1 - pow(q, j, p)) % p for j in range(1, N + 1)]
    D.append(math.prod(factors) % p)
    assert D[-1] != 0
    W.append(np.array([0] + [pow(x, -1, p) for x in factors], dtype=np.uint64))
print("D24(3), D24(9) mod p:", *D, flush=True)

# A rooted type is the sorted tuple of (order, local type index) of its children.
roots = {}

def forests(n, least=1, first=0):
    if n == 0:
        yield ()
        return
    for s in range(least, n + 1):
        for i in range(first if s == least else 0, len(roots[s])):
            for tail in forests(n - s, s, i):
                yield ((s, i),) + tail

H = {}
for s in range(1, 13):
    roots[s] = list(forests(s - 1))
    for t in range(2):
        h = np.empty((len(roots[s]), s + 1), dtype=np.uint64)
        for i, children in enumerate(roots[s]):
            f = np.ones(1, dtype=np.uint64)
            for k, j in children:
                f = np.convolve(f, H[t, k][j]) % P
            # F(z) = z*f(z); H(z) = L(F) - F(z).
            h[i, 0] = (f @ W[t][1:s + 1]) % P
            h[i, 1:] = (P - f) % P
        H[t, s] = h
assert [len(roots[s]) for s in range(1, 13)] == [
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766
]

def parts(n, least=1):
    if not n:
        yield ()
    for k in range(least, min(n, 11) + 1):
        for tail in parts(n - k, k):
            yield (k,) + tail

def prefix_ids(sizes):
    rows = np.empty((1, 0), dtype=np.int16)
    for k, g in groupby(sizes):
        m = sum(1 for _ in g)
        opt = np.array(list(combinations_with_replacement(range(len(roots[k])), m)),
                       dtype=np.int16)
        rows = np.column_stack((np.repeat(rows, len(opt), axis=0),
                                np.tile(opt, (len(rows), 1))))
    return rows

def prefix_polys(t, sizes, ids):
    f = np.ones((len(ids), 1), dtype=np.uint64)
    for col, k in enumerate(sizes):
        h = H[t, k][ids[:, col]]
        width = f.shape[1]
        g = np.zeros((len(f), width + k), dtype=np.uint64)
        for j in range(k + 1):
            g[:, j:j + width] += f * h[:, j:j + 1]
        f = g % P
    return f

# 16*(p-1)^2 fits in uint64. Split longer dot products before reduction.
def dot(a, b):
    v = (a[:, :16] @ b[:, :16].T) % P
    if a.shape[1] > 16:
        v = (v + (a[:, 16:] @ b[:, 16:].T) % P) % P
    return v

kernel, halfF, halfK = {}, {}, {}
for t in range(2):
    for k in range(1, 12):
        ij = 1 + np.arange(k + 1)[:, None] + np.arange(24 - k)
        kernel[t, k] = (H[t, k] @ W[t][ij]) % P
    halfF[t] = (P - H[t, 12][:, 1:]) % P
    ij = 2 + np.arange(12)[:, None] + np.arange(12)
    halfK[t] = (halfF[t] @ W[t][ij]) % P

# Independent edge-inclusion/exclusion checks on the order-24 star and path.
star, path = [], []
for t in range(2):
    w = list(map(int, W[t]))
    star.append(sum((-1)**j * math.comb(23, j) * pow(w[1], 23-j, p) * w[j+1]
                    for j in range(24)) % p)
    a = [1]
    for m in range(1, 25):
        a.append(sum((-1)**(j-1) * w[j] * a[m-j] for j in range(1, m+1)) % p)
    path.append(a[24])
path_half = 0
for s in range(2, 13):
    path_half = roots[s].index(((s-1, path_half),))

def scan(emit):
    for sizes in parts(23):
        k, pre = sizes[-1], sizes[:-1]
        ids = prefix_ids(pre)
        width = len(roots[k])
        cols = np.arange(width)
        step = max(1, 131072 // width)
        for start in range(0, len(ids), step):
            rows = ids[start:start + step]
            vals = [dot(prefix_polys(t, pre, rows), kernel[t, k]) for t in range(2)]
            if k == 1:
                assert [int(v[0, 0]) for v in vals] == star
            valid = cols >= rows[:, -1:] if pre and pre[-1] == k else None
            def decode(r, c):
                return ("U", tuple(zip(pre, map(int, rows[r]))) + ((k, c),))
            emit(*vals, 0, valid, decode)

    width = len(roots[12])
    cols = np.arange(width)
    for start in range(0, width, 32):
        stop = min(start + 32, width)
        vals = []
        for t in range(2):
            s = H[t, 12][:, 0]
            # Independent halves, minus assignments with equal root colors.
            equal = dot(halfK[t][start:stop], halfF[t])
            vals.append(((s[start:stop, None] * s[None, :]) % P + P - equal) % P)
        if start <= path_half < stop:
            assert [int(v[path_half-start, path_half]) for v in vals] == path
        valid = cols >= np.arange(start, stop)[:, None]
        def decode(r, c):
            return ("B", ((12, start + r), (12, c)))
        emit(*vals, 1, valid, decode)

def pack(a, b, cls):
    return (a << np.uint64(32)) | (b << np.uint64(1)) | np.uint64(cls)

def experiment():
    hist = Counter()
    classes = [0, 0]
    first_pairs = final_pairs = cross = 0
    product = 1
    wanted = set()
    with ExitStack() as stack:
        # Partition by high bits of S(3), never by centroid class.
        files = [stack.enter_context(tempfile.TemporaryFile()) for _ in range(32)]
        buf = np.empty(524288, dtype=np.uint64)
        used = 0

        def flush():
            nonlocal used
            if not used:
                return
            x = buf[:used]
            shard = (x >> np.uint64(57)).astype(np.uint8)
            ordered = x[np.argsort(shard, kind="stable")]
            lo = 0
            for f, hi in zip(files, np.bincount(shard, minlength=32).cumsum()):
                if hi > lo:
                    f.write(memoryview(ordered[lo:hi]).cast("B"))
                lo = hi
            used = 0

        def store(a, b, cls, valid, decode):
            nonlocal used
            x = pack(a, b, cls)
            x = x.ravel() if valid is None else x[valid]
            classes[cls] += len(x)
            while len(x):
                m = min(len(x), len(buf) - used)
                buf[used:used+m] = x[:m]
                used += m
                x = x[m:]
                if used == len(buf):
                    flush()

        scan(store)
        flush()
        assert classes == [27940136, 11359761], classes
        print("unique centroid, two centroids, pooled:", *classes, sum(classes), flush=True)

        for f in files:
            f.seek(0)
            x = np.fromfile(f, dtype=np.uint64)
            if not len(x):
                continue
            x.sort()
            high = x >> np.uint64(32)
            boundaries = np.flatnonzero(high[1:] != high[:-1]) + 1
            lengths = np.diff(np.r_[0, boundaries, len(x)])
            counts = np.bincount(lengths)
            hist.update({i: int(c) for i, c in enumerate(counts) if c})
            for offset in range(1, len(counts) - 1):
                ties = high[offset:] == high[:-offset]
                left, right = x[:-offset][ties], x[offset:][ties]
                first_pairs += len(left)
                cross += int(np.sum((right ^ left) & np.uint64(1)))
                # Sorted by S(9) within each first-stage bucket.
                mask31 = np.uint64((1 << 31) - 1)
                d = ((right >> np.uint64(1)) & mask31) - ((left >> np.uint64(1)) & mask31)
                same = d == 0
                final_pairs += int(same.sum())
                wanted.update(map(int, left[same] >> np.uint64(1)))
                for delta in d.tolist():
                    product = product * delta % p

    assert sum(k*v for k, v in hist.items()) == sum(classes)
    assert sum(math.comb(k, 2)*v for k, v in hist.items()) == first_pairs
    assert (product == 0) == bool(final_pairs)
    print("S(3) bucket size -> number of buckets:", dict(sorted(hist.items())))
    print("pairs after S(3):", first_pairs, "of which cross-class:", cross)
    print("pairs after S(3) and S(9):", final_pairs)
    print("product of squared S(9) differences over first-stage ties mod p:", product**2 % p,
          flush=True)
    return wanted, final_pairs

wanted, final_pairs = experiment()

if wanted:
    targets = np.array(sorted(wanted), dtype=np.uint64)
    recovered = defaultdict(list)

    def recover(a, b, cls, valid, decode):
        keys = pack(a, b, cls) >> np.uint64(1)
        hits = np.isin(keys, targets)
        if valid is not None:
            hits &= valid
        for r, c in zip(*np.nonzero(hits)):
            recovered[int(keys[r, c])].append(decode(int(r), int(c)))

    scan(recover)
    assert sum(math.comb(len(v), 2) for v in recovered.values()) == final_pairs

    def rooted_code(ref):
        return "(" + "".join(sorted(rooted_code(x) for x in roots[ref[0]][ref[1]])) + ")"

    def rebuild(desc):
        cls, refs = desc
        if cls == "U":
            children = refs
            canonical = "U(" + "".join(sorted(map(rooted_code, refs))) + ")"
        else:
            a, b = refs
            children = roots[a[0]][a[1]] + (b,)
            canonical = "B[" + ",".join(sorted(map(rooted_code, refs))) + "]"
        edges = []
        def attach(v, kids):
            for k, j in kids:
                u = len(edges) + 1
                edges.append((v, u))
                attach(u, roots[k][j])
        attach(0, children)
        assert len(edges) == 23
        return canonical, edges

    def numerator(edges):
        kids = [[] for _ in range(24)]
        for a, b in edges:
            kids[a].append(b)
        def states(v):
            d = {(1, ()): 1}
            for u in kids[v]:
                child = states(u)
                new = defaultdict(int)
                for (a, closed), c in d.items():
                    for (b, other), e in child.items():
                        tail = closed + other
                        new[a, tuple(sorted(tail + (b,)))] += c*e
                        new[a+b, tuple(sorted(tail))] -= c*e
                d = new
            return d
        signed = Counter()
        for (a, tail), c in states(0).items():
            signed[tuple(sorted(tail + (a,)))] += c
        den = [1] + [0]*276
        for j in range(1, 25):
            for i in range(276, j-1, -1):
                den[i] -= den[i-j]
        num = [0]*277
        for partition, c in signed.items():
            term = den.copy()
            for j in partition:
                for i in range(j, 277):
                    term[i] += term[i-j]
            num = [a + c*b for a, b in zip(num, term)]
        return num

    matches = 0
    for key, descs in recovered.items():
        certs = []
        residues = [key >> 31, key & ((1 << 31)-1)]
        for desc in descs:
            code, edges = rebuild(desc)
            num = numerator(edges)
            for t, q in enumerate(qs):
                assert sum(c*pow(q, i, p) for i, c in enumerate(num)) % p == residues[t]*D[t] % p
            certs.append((code, edges, num))
        for (ca, ea, na), (cb, eb, nb) in combinations(certs, 2):
            assert ca != cb
            if na == nb:
                matches += 1
                print("EXACT MATCH:", ca, ea, cb, eb, "common numerator [q^0,...,q^276]:", na)
            else:
                i = next(i for i in range(277) if na[i] != nb[i])
                print("modular tie separated:", ca, cb, "numerator coefficient", i, na[i], nb[i])
    print("exactly matching nonisomorphic pairs:", matches)
```
