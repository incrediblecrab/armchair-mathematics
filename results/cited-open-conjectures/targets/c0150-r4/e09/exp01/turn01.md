```python
import hashlib
import math
import tempfile
from bisect import bisect_right
from itertools import combinations, islice
from pathlib import Path

import numpy as np

p = (1 << 61) - 1
N = 104_636_890
sizes, children = [], []
lo, hi = [0] * 13, [0] * 13

# IDs increase by order. Nonleaf IDs in each forest decrease weakly;
# all remaining vertices can be filled with singleton branches exactly once.
def forests(rem, cap, prefix=()):
    yield prefix + (0,) * rem
    for i in range(1, bisect_right(sizes, rem, 0, cap + 1)):
        yield from forests(rem - sizes[i], i, prefix + (i,))

for s in range(1, 13):
    lo[s] = len(sizes)
    new = list(forests(s - 1, len(sizes) - 1))
    children.extend(new)
    sizes.extend([s] * len(new))
    hi[s] = len(sizes)

root_counts = [hi[s] - lo[s] for s in range(1, 13)]
assert root_counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
dp = [1] + [0] * 24
expected = {}
for s in range(1, 13):
    before = dp[24]
    for _ in range(root_counts[s - 1]):
        for j in range(s, 25):
            dp[j] += dp[j - s]
    expected[s] = dp[24] - before
assert dp[24] == N
print("rooted counts:", root_counts, "centroid census:", dp[24], flush=True)

# Packed polynomial products: each unreduced coefficient is at most
# 25*(p-1)^2 < 2^128, so adjacent digits never carry into one another.
mask128 = (1 << 128) - 1
def pack(a):
    return sum(x << (128 * i) for i, x in enumerate(a))

def digit(a, i):
    return ((a >> (128 * i)) & mask128) % p

def polymul(a, b, degree):
    v = a * b
    return pack(digit(v, i) for i in range(degree + 1))

def product(kids, factors):
    h, degree = 1, 0
    for k in kids:
        degree += sizes[k]
        h = polymul(h, factors[k], degree)
    return [digit(h, i) for i in range(degree + 1)]

def tables(q):
    den = [(1 - pow(q, j, p)) % p for j in range(1, 26)]
    inv = [pow(d, -1, p) for d in den]
    factors, coeff = [], []
    for kids in children:
        h = product(kids, factors)
        value = sum(a * b for a, b in zip(h, inv)) % p
        g = [value] + [(-x) % p for x in h]  # G_U = P_U - F_U
        coeff.append(g)
        factors.append(pack(g))
    return inv, factors, coeff, math.prod(den) % p

def value(kids, factors, inv):
    return sum(x * y for x, y in zip(product(kids, factors), inv)) % p

inv, factors, coeff, D3 = tables(3)
print("D25(3) mod p:", D3, flush=True)

# J[r][j] = L(z^(1+j) G_leaf(z)^r). Reading a reversed packed
# moment vector after multiplication contracts it against a prefix.
moments = []
J = inv[:]
while J:
    moments.append(pack(reversed(J)))
    J = [(inv[0] * x - y) % p for x, y in zip(J, J[1:])]

def rows(s):
    mass = 24 - s
    def visit(rem, cap, h, prefix):
        v = h * moments[rem]
        w = [digit(v, 24 - rem - j) for j in range(s + 1)]
        start = max(0, prefix[0] - lo[s]) if prefix else 0
        yield w, start, prefix + (0,) * rem
        for i in range(1, bisect_right(sizes, rem, 0, cap + 1)):
            newrem = rem - sizes[i]
            yield from visit(newrem, i, polymul(h, factors[i], mass - newrem),
                             prefix + (i,))
    yield from visit(mass, hi[s] - 1, 1, ())

# Exact matrix dot products over F_p. Three base-2^21 limbs suffice;
# even a dot product of two limb sums is < 13*2^44 < 2^48.
def limbs(a):
    m = (1 << 21) - 1
    return a & m, (a >> 21) & m, a >> 42

def rot(a, k):
    return ((a << k) & p) + (a >> (61 - k))

def field_dot(W, B):
    a, b, c = limbs(W)
    x, y, z, xy, xz, yz = B
    ax, by, cz = a @ x, b @ y, c @ z
    d1 = (a + b) @ xy - ax - by
    d2 = (a + c) @ xz - ax - cz + by
    d3 = (b + c) @ yz - by - cz
    out = ax + rot(d1, 21) + rot(d2, 42) + rot(d3, 2) + rot(cz, 23)
    out = (out & p) + (out >> 61)
    np.subtract(out, np.uint64(p), out=out, where=out >= p)
    return out

def blocks():
    for s in range(1, 13):
        n = hi[s] - lo[s]
        x, y, z = limbs(np.array(coeff[lo[s]:hi[s]], dtype=np.uint64))
        B = tuple(t.T for t in (x, y, z, x + y, x + z, y + z))
        stream = rows(s)
        batch = min(2048, max(1, 192_000 // n))
        count = 0
        while items := list(islice(stream, batch)):
            ws, starts, codes = zip(*items)
            st = np.array(starts, dtype=np.int64)
            M = field_dot(np.array(ws, dtype=np.uint64), B)
            if not count:
                for i, j in ((0, starts[0]), (-1, n - 1)):
                    assert int(M[i, j]) == value((lo[s] + j,) + codes[i], factors, inv)
            a = M[np.arange(n) >= st[:, None]] if st.any() else M.ravel()
            count += len(a)
            yield s, a, st, codes
        assert count == expected[s], (s, count, expected[s])

star = sum((-1)**k * math.comb(24, k) * inv[k] * pow(inv[0], 24-k, p)
           for k in range(25)) % p

# External sort in 64 disjoint high-bit ranges; rank information is
# recovered by replay only if at least one full 61-bit residue ties.
with tempfile.TemporaryDirectory() as tmp:
    paths = [Path(tmp) / str(i) for i in range(64)]
    split = np.arange(1, 64, dtype=np.uint64) << 55
    fs = [path.open("wb") for path in paths]
    def flush(parts):
        a = np.concatenate(parts)
        a.sort()
        bounds = [0, *a.searchsorted(split), len(a)]
        for f, l, r in zip(fs, bounds, bounds[1:]):
            a[l:r].tofile(f)

    total = used = 0
    parts = []
    try:
        for s, a, _, _codes in blocks():
            if total == 0:
                assert int(a[0]) == star
            parts.append(a)
            used += len(a)
            total += len(a)
            if used >= 1_000_000:
                flush(parts)
                parts, used = [], 0
        if parts:
            flush(parts)
    finally:
        for f in fs:
            f.close()
    assert total == N
    print("counts by largest branch size:", list(expected.values()), flush=True)

    ties, digest, read = {}, hashlib.sha256(), 0
    for i, path in enumerate(paths):
        a = np.fromfile(path, dtype=np.uint64)
        path.unlink()
        a.sort()
        if len(a):
            assert int(a[0]) >> 55 == int(a[-1]) >> 55 == i
        digest.update(a.astype("<u8", copy=False).tobytes())
        v, extra = np.unique(a[1:][a[1:] == a[:-1]], return_counts=True)
        ties.update((int(k), int(e) + 1) for k, e in zip(v, extra))
        read += len(a)
    assert read == N

pairs = sum(m * (m - 1) // 2 for m in ties.values())
print("p:", p, "star residue:", star, "trees:", read,
      "distinct at 3:", read - sum(m - 1 for m in ties.values()),
      "tied pairs:", pairs, "sorted uint64-LE SHA256:", digest.hexdigest(), flush=True)

def edges(kids):
    result = []
    def visit(parent, ks):
        for k in ks:
            child = len(result) + 1
            result.append((parent, child))
            visit(child, children[k])
    visit(0, kids)
    return result

def cleared_difference(A, B):
    # Integer coefficients through degree 300 from proper colorings with
    # colors 0..300. Higher colors cannot contribute. No base digit carries:
    # even unrestricted colorings of that weight number < comb(325,25)+1.
    K = 300
    bits = math.comb(325, 25).bit_length() + 1
    unit = (1 << bits) - 1
    trunc = (1 << (bits * (K + 1))) - 1
    powers = [1 << (bits * c) for c in range(K + 1)]
    memo = {}
    def fixed(ks):
        if ks not in memo:
            v = powers[:]
            for k in ks:
                child, tot = fixed(children[k])
                v = [(x * (tot - y)) & trunc for x, y in zip(v, child)]
            memo[ks] = v, sum(v) & trunc
        return memo[ks]
    u, v = fixed(A)[1], fixed(B)[1]
    h = [((u >> (bits*i)) & unit) - ((v >> (bits*i)) & unit) for i in range(K+1)]
    for j in range(1, 26):
        for i in range(K, j-1, -1):
            h[i] -= h[i-j]
    return [(i, n) for i, n in enumerate(h) if n]

if ties:
    keys = np.array(sorted(ties), dtype=np.uint64)
    found = {v: [] for v in ties}
    rank = 0
    for s, a, st, codes in blocks():
        idx = np.flatnonzero(np.isin(a, keys, kind="sort"))
        if len(idx):
            ends = np.cumsum(hi[s] - lo[s] - st)
            for k in idx:
                i = int(ends.searchsorted(k, side="right"))
                j = int(st[i] + k - (ends[i-1] if i else 0))
                kids = (lo[s] + j,) + codes[i]
                residue = int(a[k])
                assert value(kids, factors, inv) == residue
                found[residue].append((rank + int(k), kids))
        rank += len(a)
    assert rank == N and all(len(found[v]) == ties[v] for v in ties)
    inv9, fac9, _, D9 = tables(9)
    print("D25(9) mod p:", D9)
    for residue, group in found.items():
        vals = [(r, t, value(t, fac9, inv9)) for r, t in group]
        print("tie at 3:", residue, "(zero-based rank, residue at 9):",
              [(r, x) for r, _, x in vals])
        for (r, A, x), (s, B, y) in combinations(vals, 2):
            if x == y:
                print("surviving ranks:", r, s, "edge lists:", edges(A), edges(B), flush=True)
                h = cleared_difference(A, B)
                print("integer D25*(P_A-P_B), sparse (degree, coefficient):", h,
                      "certified counterexample:", not h, flush=True)
```
