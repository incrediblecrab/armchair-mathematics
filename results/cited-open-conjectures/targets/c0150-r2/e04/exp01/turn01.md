```python
from collections import Counter
from functools import cache
from itertools import chain, combinations, combinations_with_replacement, product
from math import comb, prod
import numpy as np

P = 998244353
N = 5_623_756
BLOCK = 8192

def partitions(total, limit, lo=1):
    if total == 0:
        yield ()
    for s in range(lo, min(total, limit) + 1):
        for tail in partitions(total - s, limit, s):
            yield (s,) + tail

# A rooted word is 1, followed by its child words in (size,word) order, then 0.
level = [[]]
children = {}
for n in range(1, 12):
    words = []
    for shape in partitions(n - 1, n - 1):
        pools = [combinations_with_replacement(level[s], m)
                 for s, m in Counter(shape).items()]
        for groups in product(*pools):
            limbs = tuple(chain.from_iterable(groups))
            word = 1
            for c in limbs:
                word = (word << c.bit_length()) | c
            word <<= 1
            assert word.bit_length() == 2*n and word not in children
            children[word] = limbs
            words.append(word)
    level.append(sorted(words))
assert list(map(len, level[1:])) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return [x % P for x in out]

def dot(a, b):
    assert len(a) <= len(b)
    return sum(x*y for x, y in zip(a, b)) % P

def evaluate(a, x):
    v = 0
    for t in reversed(a):
        v = (v*x + t) % P
    return v

def rooted_data(q):
    factors = [(1 - pow(q, k, P)) % P for k in range(1, 23)]
    D = prod(factors) % P
    assert D != 0
    print(f"D22({q}) mod {P} = {D}", flush=True)
    moments = [pow(x, -1, P) for x in factors]
    U, S, H = {}, {}, {}
    for words in level[1:]:
        for c in words:
            u = [1]  # U=F/z; the empty product represents a leaf.
            for child in children[c]:
                u = mul(u, H[child])
            U[c] = u
            S[c] = dot(u, moments)
            H[c] = [S[c]] + [(-x) % P for x in u]
    return moments, U, S, H

d3, d9 = rooted_data(3), rooted_data(9)
m3, U3, S3, H3 = d3

# For deg(u)<=21, sum_i w[i]*u(i) = L(z*u). Verify all 22 moments.
weights = []
for i in range(22):
    a, den = [1], 1
    for j in range(22):
        if j != i:
            a = mul(a, [-j, 1])
            den = den * (i-j) % P
    weights.append(dot(a, m3) * pow(den, -1, P) % P)
assert all(sum(w * pow(i, k, P) for i, w in enumerate(weights)) % P == m3[k]
           for k in range(22))
w = np.array(weights, dtype=np.int64)
codes = [np.array(row, dtype=np.int64) for row in level]
hvals = {s: np.array([[evaluate(H3[c], i) for i in range(22)] for c in level[s]],
                     dtype=np.int32) for s in range(1, 11)}

@cache
def group(s, m):
    if m == 1:
        return codes[s], hvals[s]
    r = len(level[s])
    count = comb(r + m - 1, m)
    it = combinations_with_replacement(range(r), m)
    ids = np.fromiter(chain.from_iterable(it), dtype=np.int16,
                      count=count*m).reshape(count, m)
    enc = np.zeros(count, dtype=np.int64)
    vals = np.empty((count, 22), dtype=np.int32)
    for lo in range(0, count, BLOCK):
        hi = min(lo + BLOCK, count)
        v = np.ones((hi-lo, 22), dtype=np.int64)
        for j in range(m):
            ix = ids[lo:hi, j]
            enc[lo:hi] <<= 2*s
            enc[lo:hi] |= codes[s][ix]
            v *= hvals[s][ix]
            v %= P
        vals[lo:hi] = v
    return enc, vals

enc = np.empty(N, dtype=np.int64)
r3 = np.empty(N, dtype=np.uint32)
pos = 0
for shape in partitions(21, 10):
    tables = [(s*m, *group(s, m)) for s, m in Counter(shape).items()]
    count = prod(len(cs) for _, cs, _ in tables)
    for lo in range(0, count, BLOCK):
        hi = min(lo + BLOCK, count)
        rank = np.arange(lo, hi, dtype=np.int64)
        c = np.ones(hi-lo, dtype=np.int64)
        v = np.ones((hi-lo, 22), dtype=np.int64)
        for mass, cs, vs in tables:
            digit = rank % len(cs)
            rank //= len(cs)
            c = (c << (2*mass)) | cs[digit]
            v *= vs[digit]
            v %= P
        sl = slice(pos, pos + hi-lo)
        enc[sl] = c << 1
        r3[sl] = ((v*w % P).sum(axis=1)) % P
        pos += hi-lo
single = pos
assert single == 3_926_353
group.cache_clear()
del tables
print("one centroid:", single, flush=True)

# For joined roots, L(F_A*F_B) = L(z * (z*U_A*U_B)).
half = level[11]
us = np.array([[evaluate(U3[c], i) for i in range(22)] for c in half], dtype=np.int64)
ss = np.array([S3[c] for c in half], dtype=np.int64)
kernel = (us * np.arange(22) % P) * w % P
for i, a in enumerate(half):
    size = len(half) - i
    sl = slice(pos, pos + size)
    enc[sl] = (a << 22) | codes[11][i:]
    equal_root = (us[i:] * kernel[i] % P).sum(axis=1)
    r3[sl] = (ss[i:]*ss[i] % P - equal_root) % P
    pos += size
assert pos - single == 1_697_403 and pos == N

check = np.sort(enc)
assert np.all(check[1:] != check[:-1])
del check
print("two centroids:", pos-single, "distinct canonical encodings:", N, flush=True)

def split_words(bits):
    out, start, depth = [], 0, 0
    for i, b in enumerate(bits):
        depth += 1 if b == "1" else -1
        assert depth >= 0
        if depth == 0:
            out.append(int(bits[start:i+1], 2))
            start = i+1
    assert depth == 0
    return tuple(out)

def decode(c):
    bits = format(int(c), "b")
    assert len(bits) == 44
    roots = split_words(bits)
    if len(roots) == 1:
        limbs = split_words(bits[1:-1])
        assert all(x in children and x.bit_length() <= 20 for x in limbs)
        return "V", limbs
    assert len(roots) == 2 and all(x in children and x.bit_length() == 22 for x in roots)
    return "E", roots

# Independent coefficient-basis evaluation for every member of every tied bucket.
def scalar(desc, data):
    kind, limbs = desc
    moments, U, S, H = data
    if kind == "E":
        a, b = limbs
        return (S[a]*S[b] - dot(mul(U[a], U[b]), moments[1:])) % P
    u = [1]
    for c in limbs:
        u = mul(u, H[c])
    return dot(u, moments)

order = np.argsort(r3)
sorted3 = r3[order]
ties = np.flatnonzero(sorted3[1:] == sorted3[:-1])
del sorted3
runs = np.split(ties, np.flatnonzero(np.diff(ties) != 1) + 1) if len(ties) else []
hist = Counter()
pair_types = Counter()
certificate = 1
survivors = []
for run in runs:
    ids = order[int(run[0]):int(run[-1])+2]
    hist[len(ids)] += 1
    vals = []
    for idx in ids:
        desc = decode(enc[idx])
        assert (desc[0] == "V") == (idx < single)
        assert scalar(desc, d3) == int(r3[idx])
        vals.append(scalar(desc, d9))
    for i, j in combinations(range(len(ids)), 2):
        a, b = int(ids[i]), int(ids[j])
        pair_types[sum((a >= single, b >= single))] += 1
        diff = (vals[i] - vals[j]) % P
        certificate = certificate * diff**2 % P
        if diff == 0:
            survivors.append((int(enc[a]), int(enc[b])))
hist[1] = N - sum(k*v for k, v in hist.items())
assert sum(hist.values()) == N-len(ties)
print("q=3 distinct buckets:", sum(hist.values()), "size histogram:", dict(sorted(hist.items())))
print("q=3 tied unordered pairs:", sum(pair_types.values()),
      "(one/one, one/two, two/two):", tuple(pair_types[k] for k in range(3)))
print("q=9 product of squared differences mod p:", certificate)
print("pairs surviving both evaluations:", len(survivors), flush=True)

@cache
def exact_prefix(word):
    # Pack the 232 integer coefficients as base-2^B digits. Even the total
    # number of unrestricted assignments on 22 vertices is at most 232^22.
    W = 231
    B = (232**22).bit_length()
    mask = (1 << (B*(W+1))) - 1
    kind, limbs = decode(word)
    if kind == "E":
        a, b = limbs
        limbs = children[a] + (b,)

    @cache
    def rooted(kids):
        sub = [rooted(children[c]) for c in kids]
        f = []
        for color in range(W+1):
            v = 1
            for total, by_color in sub:
                v = (v * (total-by_color[color])) & mask
            f.append((v << (B*color)) & mask)
        return sum(f) & mask, f

    packed = rooted(limbs)[0]
    rooted.cache_clear()
    digit = (1 << B) - 1
    return [(packed >> (B*i)) & digit for i in range(W+1)]

for a, b in survivors:
    print("surviving canonical words:", format(a, "044b"), format(b, "044b"))
    A, B = exact_prefix(a), exact_prefix(b)
    diff = next((i for i in range(232) if A[i] != B[i]), None)
    if diff is not None:
        print("first differing stable coefficient:", diff, A[diff], B[diff])
    else:
        numerator = A.copy()
        for j in range(1, 23):
            for i in range(231, j-1, -1):
                numerator[i] -= numerator[i-j]
        print("EXACT COUNTEREXAMPLE; common D22*S coefficients in ascending order:", numerator)
```
