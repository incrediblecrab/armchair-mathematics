```python
import hashlib
import itertools
import math
import tempfile
from collections import Counter, defaultdict
from contextlib import ExitStack
from functools import cache

import numpy as np

P = 2**61 - 1
q = 3
L = [None] + [pow(1 - q**j, -1, P) for j in range(1, 25)]

# A rooted type is identified by (size, index within size).
children = [[] for _ in range(13)]
H = [[] for _ in range(13)]  # H_U(z) = S_U - F_U(z)

def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % P for x in c)

def forests(rem, cap, first_size=1, first_index=0, poly=(1,), kids=()):
    if not rem:
        yield kids, poly
        return
    for s in range(first_size, min(rem, cap) + 1):
        if 0 < rem - s < s:
            continue
        for j in range(first_index if s == first_size else 0, len(H[s])):
            yield from forests(rem-s, cap, s, j, multiply(poly, H[s][j]),
                               kids + ((s, j),))

for s in range(1, 13):
    for kids, poly in forests(s-1, s-1):
        total = sum(x*L[i+1] for i, x in enumerate(poly)) % P
        children[s].append(kids)
        H[s].append((total,) + tuple(-x % P for x in poly))

root_counts = list(map(len, H[1:]))
assert root_counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
print("rooted counts:", root_counts, flush=True)

# Exact matrix products modulo P. Each 21-bit limb convolution is
# < 3*24*2**42, and the sum of five rotated residues is < 5*P < 2**64.
U = np.uint64
mask = U(P)
limb = U(2**21 - 1)

def limbs(a):
    return a & limb, (a >> 21) & limb, a >> 42

def right_matrix(rows):
    return tuple(x.T for x in limbs(np.asarray(rows, dtype=U)))

def rotate(x, k):
    return ((x << k) & mask) | (x >> (61-k))

def contract(rows, right):
    a, b, c = limbs(np.asarray(rows, dtype=U))
    d, e, f = right
    v = a @ d
    v += rotate((a @ e) + (b @ d), 21)
    v += rotate((a @ f) + (b @ e) + (c @ d), 42)
    v += rotate((b @ f) + (c @ e), 2)
    v += rotate(c @ f, 23)
    v = (v & mask) + (v >> 61)
    return np.where(v >= mask, v - mask, v)

# Independent edge-inclusion-exclusion checks for the actual star and path entries.
star = sum((-1)**j * math.comb(23, j) * L[j+1] * pow(L[1], 23-j, P)
           for j in range(24)) % P
path = [1]
for n in range(1, 25):
    path.append(sum((-1)**(j-1) * L[j] * path[n-j]
                    for j in range(1, n+1)) % P)
path_id = 0
for s in range(2, 13):
    path_id = children[s].index(((s-1, path_id),))

def batches():
    for s in range(1, 12):
        # Remove the last (largest) branch from the sorted multiset.
        # The right matrix contains L(z^(i+1) H_U) for each possible last U.
        d = 23-s
        R = right_matrix([[sum(x*L[i+j+1] for j, x in enumerate(h)) % P
                           for i in range(d+1)] for h in H[s]])
        source = forests(d, s)
        width = len(H[s])
        cols = np.arange(width)
        batch_size = min(512, max(1, 131072 // width))
        while batch := list(itertools.islice(source, batch_size)):
            keys, rows = zip(*batch)
            first = np.array([k[-1][1] if k[-1][0] == s else 0 for k in keys])
            grid = contract(rows, R)
            if s == 1:
                assert grid.shape == (1, 1) and int(grid[0, 0]) == star
            yield s, keys, 0, grid, cols >= first[:, None]

    # H_A[k] = -F_A[k] for k>0. The sign cancels in F_A F_B.
    halves = H[12]
    left = np.asarray([
        [h[0]] + [-sum(h[k]*L[k+j] for k in range(1, 13)) % P
                  for j in range(1, 13)] for h in halves], dtype=U)
    R = right_matrix(halves)
    for lo in range(0, len(halves), 48):
        hi = min(lo+48, len(halves))
        grid = contract(left[lo:hi], tuple(x[:, lo:] for x in R))
        if lo <= path_id < hi:
            assert int(grid[path_id-lo, path_id-lo]) == path[24]
        valid = np.arange(lo, len(halves)) >= np.arange(lo, hi)[:, None]
        yield 12, range(lo, hi), lo, grid, valid

# Range shards implement a single pooled sort without needing 315 MB of RAM.
cuts = np.array([i << 56 for i in range(1, 32)], dtype=U)
counts = Counter()
ties = {}
digest = hashlib.sha256()
with ExitStack() as stack:
    shards = [stack.enter_context(tempfile.TemporaryFile()) for _ in range(32)]
    for s, keys, lo, grid, valid in batches():
        values = grid[valid]
        counts[s] += values.size
        values.sort()
        ends = [0, *values.searchsorted(cuts).tolist(), values.size]
        for f, a, b in zip(shards, ends, ends[1:]):
            if b > a:
                f.write(values[a:b])

    unique_centroid = sum(counts[s] for s in range(1, 12))
    n = unique_centroid + counts[12]
    print("unique centroid:", unique_centroid, "central edge:", counts[12],
          "pooled:", n, flush=True)
    assert (unique_centroid, counts[12]) == (27940136, 11359761)

    scanned = 0
    for f in shards:
        f.seek(0)
        x = np.fromfile(f, dtype=U)
        x.sort()
        scanned += len(x)
        digest.update(x.astype("<u8", copy=False))
        repeated = x[1:][x[1:] == x[:-1]]
        for v, extra in Counter(map(int, repeated)).items():
            ties[v] = extra + 1
    assert scanned == n

print("pooled distinct residues:", n - sum(k-1 for k in ties.values()))
print("unordered pairs:", math.comb(n, 2),
      "modularly tied pairs:", sum(math.comb(k, 2) for k in ties.values()))
print("SHA256(sorted little-endian uint64):", digest.hexdigest())
print("star residue:", star, "path residue:", path[24], flush=True)

@cache
def expand(s, j):
    return tuple(expand(*u) for u in children[s][j])

def encoding(t):
    return "(" + "".join(sorted(map(encoding, t))) + ")"

def edges(t):
    result = []
    def visit(u, v):
        for child in u:
            w = len(result) + 1
            result.append((v, w))
            visit(child, w)
    visit(t, 0)
    return result

def numerator(t):
    # Through weight 276 no color above 276 contributes. Pack the coefficients
    # as base-2^200 digits: even all 277^24 unrestricted assignments fit a digit.
    K, bits = 276, 200
    trunc = (1 << (bits*(K+1))) - 1
    digit = (1 << bits) - 1
    def fixed(root):
        xs = [1 << (bits*c) for c in range(K+1)]
        for child in root:
            ys = fixed(child)
            total = sum(ys) & trunc
            xs = [(x*(total-y)) & trunc for x, y in zip(xs, ys)]
        return xs
    packed = sum(fixed(t)) & trunc
    coeff = [(packed >> (bits*i)) & digit for i in range(K+1)]
    for j in range(1, 25):
        for i in range(K, j-1, -1):
            coeff[i] -= coeff[i-j]
    return tuple(coeff)

if ties:
    survivors = defaultdict(list)
    D_at_3 = math.prod(1-q**j for j in range(1, 25)) % P
    for s, keys, lo, grid, valid in batches():
        for v in ties:
            for i, j in np.argwhere(valid & (grid == U(v))):
                i, j = int(i), int(j) + lo
                if s < 12:
                    t = tuple(expand(*u) for u in keys[i] + ((s, j),))
                    canonical = ("vertex", encoding(t))
                else:
                    a, b = expand(12, keys[i]), expand(12, j)
                    t = a + (b,)
                    canonical = ("edge", *sorted((encoding(a), encoding(b))))
                poly = numerator(t)
                assert sum(c*pow(q, k, P) for k, c in enumerate(poly)) % P == v*D_at_3 % P
                survivors[v].append((canonical, edges(t), poly))
    for v, multiplicity in ties.items():
        group = survivors[v]
        assert len(group) == len({x[0] for x in group}) == multiplicity
        for (c1, e1, p1), (c2, e2, p2) in itertools.combinations(group, 2):
            print("tie residue and centroid encodings:", v, c1, c2)
            if p1 == p2:
                print("COUNTEREXAMPLE edges:", e1, e2)
                print("common D_24 S_T coefficients, ascending:", p1)
            else:
                k = next(k for k in range(277) if p1[k] != p2[k])
                print("first differing numerator coefficient:", k, p1[k], p2[k])
```
