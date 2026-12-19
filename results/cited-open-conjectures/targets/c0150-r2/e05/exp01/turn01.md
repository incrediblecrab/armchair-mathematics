```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, product
from math import comb, prod
import numpy as np

P = 998244353
N = 14_828_074
Q = (3, 9)
U = np.uint64
inv = {}
for q in Q:
    factors = [(1 - pow(q, j, P)) % P for j in range(1, 24)]
    d = prod(factors) % P
    print(f"D_23({q}) = {d} mod {P}", flush=True)
    assert d != 0
    inv[q] = [None] + [pow(x, -1, P) for x in factors]

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, min(n, 11) + 1):
        for rest in partitions(n - s, s):
            yield (s,) + rest

def groups(part):
    return tuple((s, len(tuple(g))) for s, g in groupby(part))

# A rooted type is identified by its order and its index within that order.
catalog = {}
for n in range(1, 12):
    types = []
    for part in partitions(n - 1):
        gs = groups(part)
        pools = [combinations_with_replacement(range(len(catalog[s])), r)
                 for s, r in gs]
        for chunks in product(*pools):
            types.append(tuple((s, t) for (s, _), ids in zip(gs, chunks) for t in ids))
    assert len(set(types)) == len(types)
    catalog[n] = types
counts = [len(catalog[s]) for s in range(1, 12)]
assert counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]
print("rooted limb counts:", counts, flush=True)

H, kernel = {}, {}
for q in Q:
    h = {}
    for n, types in catalog.items():
        h[n] = []
        for children in types:
            a = [1]
            for s, t in children:
                b = h[s][t]
                c = [0] * (len(a) + s)
                for i, x in enumerate(a):
                    for j, y in enumerate(b):
                        c[i + j] += x * y
                a = [x % P for x in c]
            # F(z) = z*a(z); H(z) = L(F) - F(z).
            stable = sum(x * inv[q][i + 1] for i, x in enumerate(a)) % P
            h[n].append([stable] + [(-x) % P for x in a])
    for m in catalog:
        H[q, m] = np.asarray(h[m], dtype=U)
        w = np.array([[inv[q][1 + i + j] for j in range(m + 1)]
                      for i in range(23 - m)], dtype=U)
        kernel[q, m] = np.ascontiguousarray((w @ H[q, m].T) % U(P))

@lru_cache(None)
def choices(s, r):
    return np.array(list(combinations_with_replacement(range(len(catalog[s])), r)),
                    dtype=np.int32)

@lru_cache(None)
def equal_size_products(q, s, r):
    if r == 1:
        return H[q, s]
    ids = choices(s, r)
    a = np.ones((len(ids), 1), dtype=U)
    for col in ids.T:
        b = H[q, s][col]
        c = np.zeros((len(ids), a.shape[1] + s), dtype=U)
        for j in range(s + 1):
            c[:, j:j + a.shape[1]] += a * b[:, j:j + 1]
        a = c % U(P)
    return a

def forest_products(q, gs):
    a = np.ones((1, 1), dtype=U)
    for s, r in gs:
        b = equal_size_products(q, s, r)
        if a.shape[1] == 1:
            a = b
            continue
        na, da = a.shape
        nb, db = b.shape
        c = np.zeros((na, nb, da + db - 1), dtype=U)
        for j in range(db):
            c[:, :, j:j + da] += a[:, None, :] * b[None, :, j:j + 1]
        a = c.reshape(na * nb, da + db - 1) % U(P)
    return a

def residues(a, w):
    # Every partial dot product is < 18*(P-1)^2 < 2^64.
    out = (a[:, :18] @ w[:18]) % U(P)
    if a.shape[1] > 18:
        out = (out + (a[:, 18:] @ w[18:]) % U(P)) % U(P)
    return out

def blocks():
    for part in partitions(22):
        m, gs = part[-1], groups(part[:-1])
        a, b = (forest_products(q, gs) for q in Q)
        nc = len(catalog[m])
        floor = None
        if gs and gs[-1][0] == m:
            last = choices(*gs[-1])[:, -1]
            floor = np.tile(last, len(a) // len(last))
        step = max(1, 131072 // nc)
        for lo in range(0, len(a), step):
            hi = min(lo + step, len(a))
            u = residues(a[lo:hi], kernel[3, m])
            v = residues(b[lo:hi], kernel[9, m])
            if part == (1,) * 22:
                for q, x in ((3, u), (9, v)):
                    star = sum((-1)**j * comb(22, j) * pow(inv[q][1], 22-j, P)
                               * inv[q][j+1] for j in range(23)) % P
                    assert int(x[0, 0]) == star
            valid = None if floor is None else np.arange(nc)[None, :] >= floor[lo:hi, None]
            yield gs, m, lo, (u << U(32)) | v, valid

keys = np.empty(N, dtype=U)
pos = 0
for gs, m, lo, block, valid in blocks():
    k = block.ravel() if valid is None else block[valid]
    keys[pos:pos + len(k)] = k
    pos += len(k)
print("canonical order-23 trees:", pos, flush=True)
assert pos == N
keys.sort()

links = []
for lo in range(0, N - 1, 262144):
    hi = min(N - 1, lo + 262144)
    xor = keys[lo:hi] ^ keys[lo + 1:hi + 1]
    links.extend((lo + np.flatnonzero(xor < U(1 << 32))).tolist())

hist = Counter()
tied = survived = 0
diff_product = 1
survivor_keys = set()
for _, run in groupby(enumerate(links), lambda pair: pair[1] - pair[0]):
    row = [x for _, x in run]
    vals = list(map(int, keys[row[0]:row[-1] + 2]))
    hist[len(vals)] += 1
    for x, y in combinations(vals, 2):
        tied += 1
        diff_product = diff_product * (y - x) % P
        if x == y:
            survived += 1
            survivor_keys.add(x)
hist[1] = N - sum(k * v for k, v in hist.items())
total_pairs = comb(N, 2)
print("q=3 bucket size -> frequency:", dict(sorted(hist.items())))
print("distinct q=3 buckets:", sum(hist.values()))
print("total unordered pairs:", total_pairs)
print("excluded at q=3:", total_pairs - tied, "; tied:", tied)
print("excluded at q=9 among q=3 ties:", tied - survived, "; survived:", survived)
print("product of squared q=9 differences over q=3 ties:", pow(diff_product, 2, P))
assert (survived == 0) == (diff_product != 0)

if survivor_keys:
    del keys
    hits = defaultdict(list)
    for gs, m, lo, block, valid in blocks():
        take = np.isin(block, np.array(list(survivor_keys), dtype=U))
        if valid is not None:
            take &= valid
        for i, j in zip(*np.nonzero(take)):
            idx = lo + int(i)
            limbs = [(m, int(j))]
            for s, r in reversed(gs):
                idx, digit = divmod(idx, len(choices(s, r)))
                limbs.extend((s, int(t)) for t in choices(s, r)[digit])
            assert idx == 0
            hits[int(block[i, j])].append(tuple(sorted(limbs)))

    def edges(children):
        e = []
        def visit(u, children):
            for s, t in children:
                v = len(e) + 1
                e.append((u, v))
                visit(v, catalog[s][t])
        visit(0, children)
        assert len(e) == 22
        return e

    # Pack nonnegative integer coefficients in digits wide enough that no
    # carry is possible through weight 253, even for unrestricted colorings.
    W = 253
    bits = comb(W + 22, 22).bit_length() + 1
    digitmask = (1 << bits) - 1
    mask = (1 << (bits * (W + 1))) - 1

    @lru_cache(None)
    def exact(children):
        f = [1 << (bits * c) for c in range(W + 1)]
        for s, t in children:
            total, child = exact(catalog[s][t])
            f = [(x * (total - y)) & mask for x, y in zip(f, child)]
        return sum(f), f

    def coeffs(children):
        x = exact(children)[0]
        return [(x >> (bits * j)) & digitmask for j in range(W + 1)]

    exact_pairs = 0
    assert sum(comb(len(trees), 2) for trees in hits.values()) == survived
    for trees in hits.values():
        for left, right in combinations(trees, 2):
            assert left != right
            a, b = coeffs(left), coeffs(right)
            if a != b:
                j = next(j for j in range(W + 1) if a[j] != b[j])
                print("modular tie excluded at weight", j, ":", a[j], b[j])
            else:
                exact_pairs += 1
                num = a.copy()
                for s in range(1, 24):
                    for j in range(W, s - 1, -1):
                        num[j] -= num[j-s]
                print("COUNTEREXAMPLE edges:", edges(left), edges(right))
                print("common D_23*S, coefficients in ascending order:", num)
    print("excluded by exact coefficients:", survived - exact_pairs,
          "; exact equalities:", exact_pairs)
```
