```python
import math
from collections import Counter
from functools import lru_cache
from itertools import combinations
import numpy as np

p = 998244353
points = (3, 9)
N = 104636890
D = [math.prod(1 - pow(q, j, p) for j in range(1, 26)) % p for q in points]
print("D25(3), D25(9):", *D, flush=True)
assert all(D)
W = [np.array([0] + [pow((1 - pow(q, j, p)) % p, -1, p)
                       for j in range(1, 26)], dtype=np.uint64) for q in points]

def parts(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, min(n, 12) + 1):
        for tail in parts(n-k, k):
            yield (k,) + tail

H, trees = {}, {}

@lru_cache(maxsize=12)
def forest(a):
    if not a:
        one = np.ones((1, 1), dtype=np.uint64)
        return np.empty((1, 0), dtype=np.int16), (one, one)
    k = a[-1]
    enc, prev = forest(a[:-1])
    m = len(trees[k])
    lo = (enc[:, -1].astype(np.intp) if len(a) > 1 and a[-2] == k
          else np.zeros(len(enc), dtype=np.intp))
    count = m - lo
    parent = np.repeat(np.arange(len(enc)), count)
    child = np.arange(len(parent)) - np.repeat(np.cumsum(count)-count-lo, count)
    out = []
    for h, f in zip(H[k], prev):
        v, u = f[parent], h[child]
        g = np.zeros((len(parent), v.shape[1]+k), dtype=np.uint64)
        # Each coefficient accumulates at most 13 products before reduction.
        for j in range(k+1):
            g[:, j:j+v.shape[1]] += v * u[:, j:j+1]
        g %= p
        out.append(g)
    return np.column_stack((enc[parent], child.astype(np.int16))), tuple(out)

for n in range(1, 13):
    codes, rows = [], [[], []]
    for a in parts(n-1):
        enc, prod = forest(a)
        codes.extend(tuple(trees[k][i] for k, i in zip(a, row)) for row in enc)
        for t, f in enumerate(prod):
            s = (f @ W[t][1:n+1]) % p
            rows[t].append(np.column_stack((s, (p-f) % p)))
    trees[n] = codes
    H[n] = tuple(np.concatenate(r) for r in rows)
assert [len(trees[k]) for k in range(1, 13)] == [
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]

def mm(a, b):
    # 16*(p-1)^2 fits in uint64.
    if a.shape[1] <= 16:
        return (a @ b) % p
    return (mm(a[:, :16], b[:16]) + mm(a[:, 16:], b[16:])) % p

@lru_cache(None)
def kernel(t, d, e):
    return W[t][1 + np.arange(d+1)[:, None] + np.arange(e+1)]

def blocks():
    for a in parts(24):
        cut = min(range(1, len(a)), key=lambda i: abs(12-sum(a[:i])))
        left, right = a[:cut], a[cut:]
        x, f = forest(left)
        y, g = forest(right)
        tf = tuple(mm(f[t], kernel(t, sum(left), sum(right))) for t in range(2))
        step = max(1, 160000 // len(y))
        total = 0
        for start in range(0, len(x), step):
            sl = slice(start, start+step)
            valid = None
            if left[-1] == right[0]:
                valid = np.flatnonzero(x[sl, -1, None] <= y[None, :, 0])
            total += len(valid) if valid is not None else len(x[sl])*len(y)
            yield a, x[sl], y, (tf[0][sl], tf[1][sl]), g, valid
        assert total == math.prod(math.comb(len(trees[k])+m-1, m)
                                  for k, m in Counter(a).items())

def primary(tf, g, valid):
    v = mm(tf[0], g[0].T).ravel()
    return (v if valid is None else v[valid]).astype(np.uint32)

bits = np.array([1 << i for i in range(8)], dtype=np.uint8)

def marked(table, u):
    return (table[u >> 3] & bits[u & 7]) != 0

def mark(table, u):
    np.bitwise_or.at(table, u >> 3, bits[u & 7])

def first_pass():
    seen = np.zeros((p+7)//8, dtype=np.uint8)
    extras, total = [], 0
    for a, x, y, tf, g, valid in blocks():
        v = primary(tf, g, valid)
        total += len(v)
        if a == (1,)*24:
            for t in range(2):
                w = list(map(int, W[t]))
                star = sum((-1)**i * math.comb(24, i) * pow(w[1], 24-i, p)
                           * w[i+1] for i in range(25)) % p
                assert int(mm(tf[t], g[t].T)[0, 0]) == star
        if not len(v):
            continue
        v.sort()
        first = np.empty(len(v), dtype=bool)
        first[0], first[1:] = True, v[1:] != v[:-1]
        u = v[first]
        extras.extend((v[~first], u[marked(seen, u)]))
        mark(seen, u)
    assert total == N
    duplicates = np.concatenate(extras)
    del extras
    u, counts = np.unique(duplicates, return_counts=True)
    del duplicates
    mult = counts + 1
    ntie = int(mult.sum())
    hist = Counter({1: N-ntie})
    hist.update({i: int(c) for i, c in enumerate(np.bincount(mult)) if c})
    seen.fill(0)
    mark(seen, u)
    print("encodings:", total, "q=3 buckets by size:", dict(sorted(hist.items())),
          "tied encodings:", ntie, flush=True)
    return seen, ntie, hist

def second_pass(seen, ntie):
    keys = np.empty(ntie, dtype=np.uint64)
    ids = np.empty(ntie, dtype=np.uint32)
    pos = offset = 0
    for a, x, y, tf, g, valid in blocks():
        v = primary(tf, g, valid)
        take = np.flatnonzero(marked(seen, v))
        ix = take if valid is None else valid[take]
        row, col = np.divmod(ix, len(y))
        u, b = tf[1][row], g[1][col]
        z = (u[:, :16]*b[:, :16]).sum(axis=1) % p
        if u.shape[1] > 16:
            z = (z + (u[:, 16:]*b[:, 16:]).sum(axis=1) % p) % p
        sl = slice(pos, pos+len(take))
        keys[sl] = (v[take].astype(np.uint64) << 32) | z
        ids[sl] = offset + take
        pos += len(take)
        offset += len(v)
    assert pos == ntie and offset == N
    return keys, ids

def product_mod(v):
    r = 1
    while len(v) > 1:
        if len(v) & 1:
            r = r*int(v[-1]) % p
            v = v[:-1]
        v = v[::2]*v[1::2] % p
    return r*int(v[0]) % p if len(v) else r

seen, ntie, hist = first_pass()
keys, ids = second_pass(seen, ntie)
del seen
forest.cache_clear()
ordered = np.sort(keys)
hi = (ordered >> 32).astype(np.uint32)
prod, pairs = 1, 0
surviving_keys = set()
for gap in range(1, max(hist)):
    for i in range(0, len(hi)-gap, 250000):
        stop = min(i+250000, len(hi)-gap)
        same = hi[i:stop] == hi[i+gap:stop+gap]
        if not same.any():
            continue
        v = ordered[i:stop][same]
        diff = ordered[i+gap:stop+gap][same] - v
        surviving_keys.update(map(int, v[diff == 0]))
        pairs += len(diff)
        prod = prod*product_mod(diff) % p
assert pairs == sum(math.comb(m, 2)*c for m, c in hist.items())
print("q=3 tied unordered pairs:", pairs,
      "product of squared q=9 differences:", prod*prod % p,
      "double-tied residue keys:", len(surviving_keys), flush=True)
assert bool(prod) == (not surviving_keys)
del ordered, hi

if surviving_keys:
    selected = np.flatnonzero(np.isin(keys, np.array(sorted(surviving_keys), dtype=np.uint64)))
    target = ids[selected]
    groups = {k: [] for k in surviving_keys}
    offset = 0
    for a, x, y, tf, g, valid in blocks():
        size = len(x)*len(y) if valid is None else len(valid)
        lo, end = target.searchsorted([offset, offset+size])
        for j in range(lo, end):
            ix = int(target[j])-offset
            r, c = divmod(ix if valid is None else int(valid[ix]), len(y))
            tree = tuple(trees[k][i] for k, i in zip(a, (*x[r], *y[c])))
            groups[int(keys[selected[j]])].append(tree)
        offset += size
    assert sum(map(len, groups.values())) == len(target)

    # At weight w there are at most binom(w+24,24) unrestricted assignments.
    # Substituting q=2^width therefore packs the exact coefficients without carries.
    width = math.comb(324, 24).bit_length()
    mask = (1 << (301*width))-1
    digit = (1 << width)-1
    geom = [0] + [sum(1 << (width*j) for j in range(0, 301, k))
                  for k in range(1, 26)]

    @lru_cache(None)
    def exact_h(tree):
        f = [1]
        for child in tree:
            h = exact_h(child)
            v = [0]*(len(f)+len(h)-1)
            for i, ai in enumerate(f):
                for j, bj in enumerate(h):
                    v[i+j] += ai*bj
            f = [ai & mask for ai in v]
        s = sum(ai*geom[i+1] for i, ai in enumerate(f)) & mask
        return (s,) + tuple((-ai) & mask for ai in f)

    def encoding(tree):
        return "(" + "".join(map(encoding, tree)) + ")"

    for key, group in groups.items():
        results = []
        for tree in group:
            s = exact_h(tree)[0]
            coeff = [(s >> (width*i)) & digit for i in range(301)]
            num = coeff.copy()
            for j in range(1, 26):
                for i in range(300, j-1, -1):
                    num[i] -= num[i-j]
            for t, q in enumerate(points):
                expected = key >> 32 if t == 0 else key & 0xffffffff
                assert sum(c*pow(q, i, p) for i, c in enumerate(num)) % p == expected*D[t] % p
            results.append((encoding(tree), coeff, num))
        for (a, ca, na), (b, cb, nb) in combinations(results, 2):
            assert a != b
            w = next((i for i in range(301) if ca[i] != cb[i]), None)
            if w is None:
                assert na == nb
                print("EXACT COLLISION:", a, b, "numerator, ascending q-degree:", na)
            else:
                print("double tie split:", a, b, "weight:", w, "coefficients:", ca[w], cb[w])
```
