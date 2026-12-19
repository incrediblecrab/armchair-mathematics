```python
import itertools as it
import math
import shutil
import tempfile
from collections import Counter, defaultdict
from contextlib import ExitStack
from functools import lru_cache

import numpy as np

P = 998244353
W = 325
U64 = np.uint64
expected = (201837109, 77956341)
mom = np.zeros((2, 27), dtype=U64)
den = []
for k, q in enumerate((3, 9)):
    factors = [(1 - pow(q, j, P)) % P for j in range(1, 27)]
    den.append(math.prod(factors) % P)
    assert den[-1] != 0
    mom[k, 1:] = [pow(x, -1, P) for x in factors]
print("D26(3), D26(9):", *den, flush=True)

def parts(n, low=1):
    if n == 0:
        yield ()
    for s in range(low, min(n, 12) + 1):
        for r in parts(n - s, s):
            yield (s,) + r

# H[s][k,i,:] contains the coefficients of S_i - F_i(z).
H, children = {}, {}
@lru_cache(maxsize=28)
def forest(t):
    if not t:
        return np.ones((2, 1, 1), dtype=U64), np.empty((1, 0), dtype=np.int32)
    s = t[-1]
    h = H[s]
    if len(t) == 1:
        return h, np.arange(h.shape[1], dtype=np.int32)[:, None]
    g, ids = forest(t[:-1])
    start = ids[:, -1] if t[-2] == s else np.zeros(len(ids), dtype=np.int32)
    counts = h.shape[1] - start
    row = np.repeat(np.arange(len(ids)), counts)
    col = np.arange(len(row)) - np.repeat(np.cumsum(counts) - counts - start, counts)
    newids = np.column_stack((ids[row], col)).astype(np.int32)
    a, b = g[:, row, :], h[:, col, :]
    out = np.zeros((2, len(row), g.shape[2] + s), dtype=U64)
    for j in range(s + 1):
        out[:, :, j:j + g.shape[2]] += a * b[:, :, j, None]
    # At most 13 products of reduced residues per coefficient.
    return out % P, newids

for s in range(1, 14):
    blocks, catalog = [], []
    for t in parts(s - 1):
        g, ids = forest(t)
        st = (g @ mom[:, 1:s + 1, None]) % P
        blocks.append(np.concatenate((st, (P - g) % P), axis=2))
        catalog.extend(tuple(zip(t, map(int, row))) for row in ids)
    H[s] = np.concatenate(blocks, axis=1)
    children[s] = catalog

sizes = {s: len(c) for s, c in children.items()}
@lru_cache(None)
def cardinality(t):
    return math.prod(math.comb(sizes[s] + m - 1, m) for s, m in Counter(t).items())

partitions = list(parts(25))
counts = (sum(map(cardinality, partitions)), math.comb(sizes[13] + 1, 2))
print("rooted order 13:", sizes[13], "centroid-class counts:", counts, flush=True)
assert sizes[13] == 12486 and counts == expected

def split(t):
    def cost(i):
        a, b = cardinality(t[:i]), cardinality(t[i:])
        return max(a, b), a * b, abs(sum(t[:i]) - sum(t[i:]))
    i = min(range(1, len(t)), key=cost)
    return t[:i], t[i:]

def tiles(a, b, lt, rt, cls):
    # Evaluate L(z*a*b). Project the higher-degree side against the moments
    # first, leaving at most 13 products in the dot product for each tree.
    swap = a.shape[2] < b.shape[2]
    if swap:
        a, b = b, a
    d, e = a.shape[2], b.shape[2]
    assert e <= 13 and d + e - 1 <= 26
    dual = np.zeros((2, a.shape[1], e), dtype=U64)
    for j in range(0, d, 16):
        ix = np.arange(j, min(j + 16, d))
        mat = mom[:, 1 + ix[:, None] + np.arange(e)]
        dual += (a[:, :, j:j + len(ix)] @ mat) % P
    dual %= P
    bt = b.transpose(0, 2, 1)
    nc = b.shape[1]
    step = max(1, 131072 // nc)
    for i in range(0, a.shape[1], step):
        v = (dual[:, i:i + step] @ bt) % P
        key = (v[0] << 32) | (v[1] << 1) | cls
        mask = None
        if lt is not None:
            mask = ((rt[i:i + step, None] >= lt[None, :]) if swap else
                    (lt[i:i + step, None] <= rt[None, :]))
            key = key[mask]
        if key.size:
            yield key.ravel(), (i, nc, swap, mask)

def batches():
    for t in partitions:
        l, r = split(t)
        a, ia = forest(l)
        b, ib = forest(r)
        lt, rt = (ia[:, -1], ib[:, 0]) if l[-1] == r[0] else (None, None)
        for key, desc in tiles(a, b, lt, rt, 0):
            yield key, (0, l, ia, r, ib, desc)
    h = H[13]
    ids = np.arange(sizes[13], dtype=np.int32)[:, None]
    # F_A(z)/z times H_B(z), followed by multiplication by z and L.
    for key, desc in tiles((P - h[:, :, 1:]) % P, h, ids[:, 0], ids[:, 0], 1):
        yield key, (1, (13,), ids, (13,), ids, desc)

# Independently check the two evaluation formulas on the 26-vertex star
# and path, by inclusion-exclusion on the monochromatic edges.
leaf = ((1,),)  # Only the catalog index 0 is needed for the one-vertex limb.
path_id = 0
for s in range(2, 14):
    path_id = children[s].index(((s - 1, path_id),))
star_g, _ = forest((1,) * 25)
for k in range(2):
    m = list(map(int, mom[k]))
    star = sum((-1)**j * math.comb(25, j) * m[j + 1] * pow(m[1], 25 - j, P)
               for j in range(26)) % P
    assert star == sum(int(x) * m[i + 1] for i, x in enumerate(star_g[k, 0])) % P
    path = [1]
    for n in range(1, 27):
        path.append(sum((-1)**(j - 1) * m[j] * path[n - j]
                        for j in range(1, n + 1)) % P)
    h = H[13][:, path_id:path_id + 1]
    pk = int(next(tiles((P - h[:, :, 1:]) % P, h, None, None, 1))[0][0])
    assert (pk >> 32 if k == 0 else (pk & 0xffffffff) >> 1) == path[26]

def modprod(x):
    acc = 1
    while len(x):
        if len(x) & 1:
            acc = acc * int(x[-1]) % P
            x = x[:-1]
        x = (x[::2] * x[1::2]) % P
    return acc

hist = Counter()
targets = set()
pairs = cross = processed = 0
product = 1
def check_bucket(keys):
    global pairs, cross, processed, product
    if not len(keys):
        return
    processed += len(keys)
    keys.sort(kind="stable")
    x = keys >> 32
    y = (keys & 0xffffffff) >> 1
    breaks = np.flatnonzero(x[1:] != x[:-1]) + 1
    lengths = np.diff(np.r_[0, breaks, len(keys)])
    bc = np.bincount(lengths)
    hist.update({i: int(c) for i, c in enumerate(bc) if c})
    for gap in range(1, len(bc) - 1):
        tie = x[gap:] == x[:-gap]
        pairs += int(np.count_nonzero(tie))
        cross += int(np.count_nonzero(tie & (((keys[gap:] ^ keys[:-gap]) & 1) != 0)))
        delta = y[gap:][tie] - y[:-gap][tie]
        product = product * modprod(delta) % P
    both = (keys[1:] >> 1) == (keys[:-1] >> 1)
    targets.update(map(int, keys[1:][both] >> 1))

# Spill only packed evaluations, not graphs. A pair of residues can be
# mapped back to every matching centroid encoding by deterministic replay.
shift = 23
nb = ((P - 1) >> shift) + 1
free = shutil.disk_usage(tempfile.gettempdir()).free
span = max(1, min(nb, (free // 2) // (21 << 20)))
buffer = np.empty(1 << 20, dtype=U64)
for lo in range(0, nb, span):
    hi = min(nb, lo + span)
    bounds = np.arange(lo, hi + 1, dtype=U64) << (32 + shift)
    with ExitStack() as stack:
        files = [stack.enter_context(tempfile.TemporaryFile()) for _ in range(lo, hi)]
        def spill(n):
            if not n:
                return
            a = buffer[:n]
            a.sort(kind="stable")
            cuts = a.searchsorted(bounds)
            assert cuts[0] == 0 and cuts[-1] == n
            for f, u, v in zip(files, cuts[:-1], cuts[1:]):
                if v > u:
                    f.write(memoryview(a[u:v]).cast("B"))
        used = 0
        actual = [0, 0]
        for keys, desc in batches():
            actual[desc[0]] += len(keys)
            if lo != 0 or hi != nb:
                keys = keys[(keys >= bounds[0]) & (keys < bounds[-1])]
            pos = 0
            while pos < len(keys):
                take = min(len(buffer) - used, len(keys) - pos)
                buffer[used:used + take] = keys[pos:pos + take]
                used += take
                pos += take
                if used == len(buffer):
                    spill(used)
                    used = 0
        spill(used)
        assert tuple(actual) == expected
        for f in files:
            f.seek(0)
            check_bucket(np.fromfile(f, dtype=U64))
    print("first-residue buckets processed:", hi, "/", nb, "trees:", processed, flush=True)

assert processed == sum(expected) == sum(i*c for i, c in hist.items())
assert pairs == sum(math.comb(i, 2)*c for i, c in hist.items())
assert bool(targets) == (product == 0)
print("q=3 bucket histogram:", sorted(hist.items()))
print("tied unordered pairs:", pairs, "cross-class ties:", cross)
print("product of squared q=9 differences mod p:", product**2 % P)
print("distinct double-tie keys:", len(targets), flush=True)

@lru_cache(None)
def rooted(s, i):
    return tuple(rooted(*v) for v in children[s][i])

def enc(t):
    return "(" + "".join(sorted(map(enc, t))) + ")"

def decode(desc, pos):
    cls, l, ia, r, ib, (start, nc, swap, mask) = desc
    flat = int(np.flatnonzero(mask)[pos]) if mask is not None else pos
    i, j = divmod(flat, nc)
    i += start
    if swap:
        i, j = j, i
    a = tuple(rooted(s, int(v)) for s, v in zip(l, ia[i]))
    b = tuple(rooted(s, int(v)) for s, v in zip(r, ib[j]))
    if cls:
        return "B" + "".join(sorted((enc(a[0]), enc(b[0])))), a[0] + (b[0],)
    return "U" + enc(a + b), a + b

def edges(t):
    counter, out = it.count(), []
    def visit(a, parent=None):
        v = next(counter)
        if parent is not None:
            out.append((parent, v))
        for child in a:
            visit(child, v)
    visit(t)
    assert len(out) == 25
    return out

def exact_coeffs(tree):
    # Carry-free packing: at weight w the unrestricted count is at most
    # binom(w+25,25), including for every intermediate subtree product.
    bits = math.comb(W + 25, 25).bit_length() + 1
    mask = (1 << (bits * (W + 1))) - 1
    def conditional(t):
        f = [1 << (bits*c) for c in range(W + 1)]
        for child in t:
            g, total = conditional(child)
            f = [(x * (total - y)) & mask for x, y in zip(f, g)]
        return f, sum(f)
    value = conditional(tree)[1]
    digit = (1 << bits) - 1
    return tuple((value >> (bits*w)) & digit for w in range(W + 1))

if targets:
    lookup = np.array(sorted(targets), dtype=U64)
    found = defaultdict(list)
    for keys, desc in batches():
        for j in np.flatnonzero(np.isin(keys >> 1, lookup)):
            key = int(keys[j]) >> 1
            code, tree = decode(desc, int(j))
            found[key].append((code, tree, exact_coeffs(tree)))
    assert set(found) == targets
    for key, group in found.items():
        assert len(group) >= 2 and len({g[0] for g in group}) == len(group)
        for (c1, t1, a), (c2, t2, b) in it.combinations(group, 2):
            w = next((w for w in range(W + 1) if a[w] != b[w]), None)
            if w is not None:
                print("double tie separated:", key, c1, c2, "weight/counts:", w, a[w], b[w])
            else:
                num = list(a)
                for j in range(1, 27):
                    for i in range(W, j - 1, -1):
                        num[i] -= num[i-j]
                for k, q in enumerate((3, 9)):
                    residue = key >> 31 if k == 0 else key & ((1 << 31) - 1)
                    assert sum(x * pow(q, i, P) for i, x in enumerate(num)) % P == den[k] * residue % P
                print("COUNTEREXAMPLE:", c1, edges(t1), c2, edges(t2))
                print("common numerator coefficients, ascending:", num)
else:
    print("All 279793450 canonical encodings separated; no exact-coefficient comparisons needed.")
```
