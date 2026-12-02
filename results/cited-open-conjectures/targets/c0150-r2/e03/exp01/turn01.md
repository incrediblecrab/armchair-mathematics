```python
from bisect import bisect_left
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod
from operator import mul
import numpy as np

P, N, EXPECTED = 998244353, 21, 2144505
levels = [[] for _ in range(11)]
children = {}

# A 1 opens a vertex, a 0 closes it. Children are in decreasing code order.
def pack(cs, initial=1):
    x = initial
    for c in cs:
        x = (x << c.bit_length()) | c
    return x

def tree(cs):
    return pack(cs) << 1

def forests(total, cap):
    if total == 0:
        yield ()
        return
    for s in range(1, min(total, cap.bit_length() // 2, 10) + 1):
        for c in levels[s]:
            if c > cap:
                break
            for rest in forests(total - s, c):
                yield (c,) + rest

for n in range(1, 11):
    for cs in forests(n - 1, (1 << 20) - 1):
        c = tree(cs)
        assert c not in children and c.bit_length() == 2 * n
        children[c] = cs
        levels[n].append(c)
    levels[n].sort()
assert list(map(len, levels[1:])) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719]

def branch_product(cs, H):
    a = [1]
    for c in cs:
        b = H[c]
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        a = [x % P for x in out]
    return a

def prepare(q):
    factors = [(1 - pow(q, k, P)) % P for k in range(1, N + 1)]
    D = prod(factors) % P
    assert D != 0
    # w[i] = L(z^(i+1)); the extra z is the root's weight.
    w = [pow(f, -1, P) for f in factors]
    H = {}
    for layer in levels[1:]:
        for c in layer:
            a = branch_product(children[c], H)
            S = sum(map(mul, a, w)) % P
            H[c] = [S] + [(-x) % P for x in a]
    print(f"D_21({q}) mod {P} = {D}", flush=True)
    return w, H

w3, h3 = prepare(3)
w9, h9 = prepare(9)
codes = np.empty(EXPECTED, dtype=np.uint64)
res3 = np.empty(EXPECTED, dtype=np.uint32)
pos = 0

# Every order-21 tree has a unique centroid. Removing it gives a
# multiset of limbs of orders <= 10 totaling 20. Peel off its largest
# code B and contract the other limbs' product against L(z^(i+1) H_B).
for r in range(1, 11):
    layer = levels[r]
    tail_bits = 2 * (20 - r)
    heads = [((1 << (2 * r)) | c) << tail_bits for c in layer]
    moments = [
        [sum(map(mul, h3[c], w3[i:])) % P for i in range(21 - r)]
        for c in layer
    ]
    for cs in forests(20 - r, layer[-1]):
        a = branch_product(cs, h3)
        suffix = pack(cs, 0)
        for j in range(bisect_left(layer, cs[0]), len(layer)):
            codes[pos] = (heads[j] | suffix) << 1
            res3[pos] = sum(map(mul, a, moments[j])) % P
            pos += 1

assert pos == EXPECTED
distinct_codes = np.unique(codes).size
assert distinct_codes == pos
print("distinct canonical order-21 encodings:", distinct_codes, flush=True)

def unpack(c):
    cs, depth, limb = [], 0, 0
    for b in bin(c)[3:-1]:
        limb = (limb << 1) | int(b)
        depth += 1 if b == "1" else -1
        assert depth >= 0
        if depth == 0:
            cs.append(limb)
            limb = 0
    assert depth == 0 and tree(cs) == c and cs == sorted(cs, reverse=True)
    return tuple(cs)

def direct(c, w, H):
    return sum(map(mul, branch_product(unpack(c), H), w)) % P

# Independent inclusion-exclusion check: for the star, keeping k
# edges gives one component of order k+1 and 20-k isolated vertices.
star = tree([tree(())] * 20)
for w, H in [(w3, h3), (w9, h9)]:
    s = sum((-1)**k * comb(20, k) * w[k] * pow(w[0], 20-k, P)
            for k in range(21)) % P
    assert direct(star, w, H) == s
    if w is w3:
        assert res3[codes == star].tolist() == [s]

order = np.argsort(res3)
sorted3 = res3[order]
equal = np.flatnonzero(sorted3[1:] == sorted3[:-1])
runs = np.split(equal, np.flatnonzero(np.diff(equal) != 1) + 1)
hist = Counter()
pairs = 0
squared_product = 1
survivors = []
sample = None
for run in runs:
    if not len(run):
        continue
    idx = order[int(run[0]):int(run[-1]) + 2]
    hist[len(idx)] += 1
    bucket = []
    for i in idx:
        c = int(codes[i])
        assert direct(c, w3, h3) == int(res3[i])
        bucket.append((c, direct(c, w9, h9)))
    for (c, x), (d, y) in combinations(bucket, 2):
        pairs += 1
        squared_product = squared_product * (x - y)**2 % P
        if sample is None:
            sample = (int(res3[idx[0]]), format(c, "b"), x, format(d, "b"), y)
        if x == y:
            survivors.append((c, d))

hist[1] = pos - sum(k * v for k, v in hist.items())
assert sum(hist.values()) == pos - len(equal)
assert sum(k * v for k, v in hist.items()) == pos
print("q=3 distinct buckets:", sum(hist.values()))
print("q=3 bucket size -> frequency:", dict(sorted(hist.items())))
print("unordered pairs tied at q=3:", pairs)
print("product of squared q=9 differences over those pairs mod P:", squared_product)
print("pairs tied at both evaluations:", len(survivors))
if sample:
    print("sample (common S(3), code A, S_A(9), code B, S_B(9)):", sample)

@cache
def cuts(c):
    # Count edge subsets by (root component size, other component sizes).
    states = {(1, ()): 1}
    for child in unpack(c):
        nxt = Counter()
        for (a, u), m in states.items():
            for (b, v), k in cuts(child).items():
                nxt[a + b, tuple(sorted(u + v))] += m * k
                nxt[a, tuple(sorted(u + v + (b,)))] += m * k
        states = nxt
    return states

@cache
def numerator(c):
    partitions = Counter()
    for (a, others), count in cuts(c).items():
        partitions[tuple(sorted(others + (a,)))] += count
    assert sum(partitions.values()) == 1 << 20
    D = 210
    ans = [0] * (D + 1)
    for parts, count in partitions.items():
        assert sum(parts) == N
        term = [1] + [0] * D
        for s in parts:
            for j in range(s, D + 1):
                term[j] += term[j - s]
        sign_count = (-1)**(N - len(parts)) * count
        for j, x in enumerate(term):
            ans[j] += sign_count * x
    for s in range(1, N + 1):
        for j in range(D, s - 1, -1):
            ans[j] -= ans[j - s]
    return tuple(ans)

def edges(c):
    out = []
    def visit(code, root):
        end = root
        for child in unpack(code):
            out.append((root, end + 1))
            end = visit(child, end + 1)
        return end
    assert visit(c, 0) == 20
    return out

exact_matches = 0
for c, d in survivors:
    a, b = numerator(c), numerator(d)
    if a == b:
        exact_matches += 1
        print("COUNTEREXAMPLE codes:", format(c, "b"), format(d, "b"))
        print("edge lists:", edges(c), edges(d))
        print("common D_21*S coefficients, degrees 0 through 210:", list(a))
    else:
        j = next(i for i in range(211) if a[i] != b[i])
        print("modular survivor separated exactly:", format(c, "b"), format(d, "b"),
              "first differing numerator degree and coefficients:", j, a[j], b[j])
print("exact order-21 counterexamples:", exact_matches)
```
