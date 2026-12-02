```python
import itertools as it
import math
import tempfile
from functools import lru_cache
import numpy as np

p = (1 << 61) - 1
ell = [0] + [pow(1 - (1 << k), -1, p) for k in range(1, 25)]
assert all((1 - (1 << k)) * ell[k] % p == 1 for k in range(1, 25))
expected = {21: 2144505, 22: 5623756, 23: 14828074, 24: 39299897}
root_counts = [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
factors = [[] for _ in root_counts]
codes = [[] for _ in root_counts]

def partitions(total, cap):
    if not total:
        yield ()
    for k in range(min(total, cap), 0, -1):
        for tail in partitions(total - k, k):
            yield (k,) + tail

def runs(shape):
    return [(s, len(tuple(g))) for s, g in it.groupby(shape)]

def choices(s, m):
    return it.combinations_with_replacement(range(len(factors[s])), m)

def root_code(branches):
    return "(" + "".join(sorted(branches)) + ")"

def convolution(a, b, reduce):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return tuple(map(reduce, out))

for s in range(1, 13):
    for shape in partitions(s-1, s-1):
        groups = runs(shape)
        for selection in it.product(*(choices(k, m) for k, m in groups)):
            h, children = (1,), []
            for (k, _), ids in zip(groups, selection):
                for i in ids:
                    h = convolution(h, factors[k][i], lambda x: x % p)
                    children.append(codes[k][i])
            f = sum(x*ell[j+1] for j, x in enumerate(h)) % p
            factors[s].append((f,) + tuple(-x % p for x in h))
            codes[s].append(root_code(children))
    assert len(set(codes[s])) == len(codes[s]) == root_counts[s]

def pack(high_to_low, width):
    x = 0
    for v in high_to_low:
        x = (x << width) | v
    return x

@lru_cache(maxsize=32)
def reversed_factors(s, width):
    return tuple(pack(f, width) for f in factors[s])

def projection(n, r, degree, nfactors):
    # No coefficient carries in the packed product: each output coefficient
    # is below p**(nfactors+1) * product(branch_size+1).
    width = 8*((61*(nfactors+1) + degree + 8)//8)
    kernel = pack(reversed(ell[1:n+1]), width)
    mask = (1 << width) - 1
    def project(reversed_product):
        y = (reversed_product * kernel) >> (degree*width)
        h = []
        for _ in range(r+1):
            h.append((y & mask) % p)
            y >>= width
        return h
    return width, project

M = np.uint64(p)
limb = np.uint64((1 << 21) - 1)

def limbs(a):
    return tuple((a >> k) & limb for k in (0, 21, 42))

right = {s: tuple(x.T for x in limbs(np.asarray(factors[s], dtype=np.uint64)))
         for s in range(1, 13)}

def rotate(v, k):
    return ((v << k) & M) + (v >> (61-k))

def field_dot(rows, s):
    # Each limb convolution is < 3*13*2**42. The sum of the five
    # rotated residues is < 5*2**61, so uint64 suffices throughout.
    a, b, c = limbs(np.asarray(rows, dtype=np.uint64))
    x, y, z = right[s]
    t = ((a @ x) + rotate((a @ y) + (b @ x), 21)
         + rotate((a @ z) + (b @ y) + (c @ x), 42)
         + rotate((b @ z) + (c @ y), 2) + rotate(c @ z, 23))
    t = (t & M) + (t >> 61)
    return np.where(t >= M, t - M, t)

def blocks(n):
    for shape in partitions(n-1, (n-1)//2):
        r, tail = shape[0], shape[1:]
        groups = runs(tail)
        width, project = projection(n, r, sum(tail), len(tail))
        options = []
        for k, m in groups:
            polys = reversed_factors(k, width)
            options.append([(ids, math.prod(polys[i] for i in ids))
                            for ids in choices(k, m)])
        stream = it.product(*options)
        batch = max(1, min(256, 120000//len(factors[r])))
        while rows := list(it.islice(stream, batch)):
            h = [project(math.prod(v for ids, v in row)) for row in rows]
            low = [row[0][0][-1] if tail and tail[0] == r else 0 for row in rows]
            def code(i, j):
                return "V" + root_code([codes[r][j]] +
                    [codes[k][u] for (k, _), (ids, _) in zip(groups, rows[i])
                     for u in ids])
            yield False, field_dot(h, r), np.asarray(low), code

    if n % 2 == 0:
        r = n//2
        width, project = projection(n, r, r-1, 1)
        batch = max(1, 120000//len(factors[r]))
        for start in range(0, len(factors[r]), batch):
            ids = range(start, min(start+batch, len(factors[r])))
            h = [project(pack((-x % p for x in factors[r][i][1:]), width)) for i in ids]
            assert all(row[0] == factors[r][i][0] for row, i in zip(h, ids))
            def code(i, j):
                return "E" + "".join(sorted((codes[r][start+i], codes[r][j])))
            yield True, field_dot(h, r), np.asarray(ids), code

def numerator(n, code):
    forest = []
    stack = [forest]
    for ch in code[1:]:
        if ch == "(":
            node = []
            stack[-1].append(node)
            stack.append(node)
        else:
            assert ch == ")" and len(stack) > 1
            stack.pop()
    assert len(stack) == 1 and len(forest) == (2 if code[0] == "E" else 1)
    tree = forest[0] if code[0] == "V" else forest[0] + [forest[1]]
    d = n*(n-1)//2
    # Absolute coefficient bound for D_n F through degree d:
    # at most 2**n signed shifts of unrestricted weak-composition counts.
    w = (2 * (1 << n) * math.comb(d+n-1, n-1) + 1).bit_length()
    base = 1 << w
    mask = (1 << (w*(d+1))) - 1
    inv = [0] + [sum(1 << (j*w) for j in range(0, d+1, k)) for k in range(1, n+1)]
    def dp(node):
        h = (1,)
        for child in node:
            f, g = dp(child)
            h = convolution(h, (f,) + tuple((-x) & mask for x in g), lambda x: x & mask)
        return sum(x*inv[j+1] for j, x in enumerate(h)) & mask, h
    value = dp(tree)[0]
    for k in range(1, n+1):
        value = (value - (value << (w*k))) & mask
    coeffs = []
    for _ in range(d+1):
        c = value & (base-1)
        if c >= base//2:
            c -= base
        coeffs.append(c)
        value = (value-c) >> w
    return tuple(coeffs)

def check(n):
    counts, ties = [0, 0], set()
    gaps, prev = [None, None], [None, None]
    repeats = 0
    with tempfile.TemporaryDirectory() as work:
        files = [tempfile.TemporaryFile(dir=work) for _ in range(8)]
        try:
            for balanced, a, low, _ in blocks(n):
                vals = (a[np.arange(a.shape[1]) >= low[:, None]]
                        if low.any() else a.ravel())
                counts[balanced] += vals.size
                bins = vals >> 58
                tagged = (vals << 1) | int(balanced)
                for b in range(8):
                    files[b].write(tagged[bins == b].tobytes())
            halves = root_counts[n//2] if not n % 2 else 0
            assert counts[1] == halves*(halves+1)//2 and sum(counts) == expected[n]
            for f in files:
                f.seek(0)
                data = np.fromfile(f, dtype=np.uint64)
                data.sort()
                for kind in (0, 1):
                    v = (data if kind == 0 else data[(data & 1) != 0]) >> 1
                    if not v.size:
                        continue
                    if prev[kind] is not None:
                        gap = int(v[0]) - prev[kind]
                        gaps[kind] = gap if gaps[kind] is None else min(gaps[kind], gap)
                    prev[kind] = int(v[-1])
                    if v.size > 1:
                        diff = np.diff(v)
                        gap = int(diff.min())
                        gaps[kind] = gap if gaps[kind] is None else min(gaps[kind], gap)
                        if kind == 0 and gap == 0:
                            matches = v[1:][diff == 0]
                            repeats += matches.size
                            ties.update(map(int, matches))
        finally:
            for f in files:
                f.close()
    if counts[1]:
        assert gaps[1] == {22: 1945549, 24: 6094}[n], (n, gaps)
    print(f"n={n} unique_centroid={counts[0]} balanced={counts[1]} "
          f"total={sum(counts)} distinct={sum(counts)-repeats} "
          f"min_gap={gaps[0]} balanced_min_gap={gaps[1]}", flush=True)
    if ties:
        recovered = {t: [] for t in ties}
        for _, a, low, code in blocks(n):
            for t in ties:
                for i, j in zip(*np.nonzero(a == t)):
                    if j >= low[i]:
                        recovered[t].append(code(i, j))
        assert sum(len(v)-1 for v in recovered.values()) == repeats
        for t, cs in recovered.items():
            assert len(set(cs)) == len(cs) >= 2
            polys = [numerator(n, c) for c in cs]
            dn = math.prod(1-(1 << j) for j in range(1, n+1)) % p
            assert all(sum(x << j for j, x in enumerate(poly)) % p == dn*t % p for poly in polys)
            for i, j in it.combinations(range(len(cs)), 2):
                k = next((k for k, (x, y) in enumerate(zip(polys[i], polys[j])) if x != y), None)
                print("tie", n, t, cs[i], cs[j],
                      ("equal; D_n F coefficients from degree 0", polys[i]) if k is None
                      else ("different at degree", k, polys[i][k], polys[j][k]), flush=True)

for order in range(21, 25):
    check(order)
```
