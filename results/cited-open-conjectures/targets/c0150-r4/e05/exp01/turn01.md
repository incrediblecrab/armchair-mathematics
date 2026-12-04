```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import prod
import numpy as np

p, expected = 998244353, 2144505
half = p // 2
assert 21 * half**2 + half < 2**63

children, size = [], []
first, stop = [0] * 11, [0] * 11

def blocks(rem, lower, cap, prefix=()):
    # A block completes prefix with one branch ID in [lo, hi).
    if rem <= cap:
        lo = max(lower, first[rem])
        if lo < stop[rem]:
            yield prefix, rem, lo, stop[rem]
    for b in range(lower, stop[min(cap, rem // 2)]):
        yield from blocks(rem - size[b], b, cap, prefix + (b,))

for n in range(1, 11):
    first[n] = len(children)
    layer = [()] if n == 1 else [
        prefix + (b,)
        for prefix, _, lo, hi in blocks(n - 1, 0, n - 1)
        for b in range(lo, hi)
    ]
    assert len(set(layer)) == len(layer)
    children.extend(layer)
    size.extend([n] * len(layer))
    stop[n] = len(children)

counts = [stop[n] - first[n] for n in range(1, 11)]
assert counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719]
print("Rooted branch counts, sizes 1..10:", counts)

def center(x):
    return (x + half) % p - half

def branch_product(code, factors):
    g = np.array([1], dtype=np.int64)
    for b in code:
        g = center(np.convolve(g, factors[b]))
    return g

def tables(q):
    den = [(1 - pow(q, k, p)) % p for k in range(1, 22)]
    assert all(den)
    inv = center(np.array([0] + [pow(x, -1, p) for x in den], dtype=np.int64))
    factors = []
    for code in children:
        g = branch_product(code, factors)   # F(z) = z*g(z)
        value = center(g @ inv[1:len(g) + 1])
        factors.append(np.concatenate(([value], -g)))
    return factors, inv, prod(den) % p

f3, inv3, d3 = tables(3)
f9, inv9, d9 = tables(9)
print("D_21(3), D_21(9) modulo p:", d3, d9)

# W[s][b,k] = L(z^(1+k) * (P_b-F_b(z))) for a final branch b of size s.
W = {}
for s in range(1, 11):
    indices = 1 + np.arange(s + 1)[:, None] + np.arange(21 - s)[None, :]
    W[s] = center(np.stack(f3[first[s]:stop[s]]) @ inv3[indices])

res = np.empty(expected, dtype=np.uint32)
starts, descriptions = [], []
n = 0
for prefix, s, lo, hi in blocks(20, 0, 10):
    starts.append(n)
    descriptions.append((prefix, lo))
    g = branch_product(prefix, f3)
    res[n:n + hi - lo] = (W[s][lo - first[s]:hi - first[s]] @ g) % p
    n += hi - lo
assert n == expected
print("Canonical 21-vertex centroid codes:", n)

def code_at(i):
    j = bisect_right(starts, i) - 1
    prefix, lo = descriptions[j]
    return prefix + (lo + i - starts[j],)

def direct(code, factors, inv):
    g = branch_product(code, factors)
    return int(g @ inv[1:len(g) + 1]) % p

order = np.argsort(res)
sorted3 = res[order]
equal = np.flatnonzero(sorted3[:-1] == sorted3[1:])
runs = np.split(equal, np.flatnonzero(np.diff(equal) != 1) + 1) if equal.size else []
hist, survivors = Counter(), []
pair_count, square_product = 0, 1
for run in runs:
    ids = order[int(run[0]):int(run[-1]) + 2]
    hist[len(ids)] += 1
    bucket = []
    for i in map(int, ids):
        code = code_at(i)
        assert direct(code, f3, inv3) == int(res[i])
        bucket.append((code, direct(code, f9, inv9)))
    for (a, x), (b, y) in combinations(bucket, 2):
        pair_count += 1
        square_product = square_product * (x - y)**2 % p
        if x == y:
            survivors.append((a, b))

hist[1] = n - sum(k * v for k, v in hist.items())
print("q=3 distinct residues:", sum(hist.values()))
print("q=3 bucket size -> number of buckets:", sorted(hist.items()))
print("SHA256 of sorted q=3 residues, little-endian uint32:", sha256(sorted3.astype("<u4").tobytes()).hexdigest())
print("Pairs tied at q=3:", pair_count)
print("Product of squared q=9 differences over those pairs, modulo p:", square_product)
print("Pairs tied at both points:", len(survivors))

# Independent integer certificate for any survivor, using edge inclusion-exclusion.
D = [1]
for k in range(1, 22):
    old = D
    D = old + [0] * k
    for j, x in enumerate(old):
        D[j + k] -= x

@cache
def rooted(b):
    return tuple(rooted(u) for u in children[b])

def tree(code):
    return tuple(rooted(b) for b in code)

def parentheses(t):
    return "(" + "".join(sorted(parentheses(u) for u in t)) + ")"

@cache
def forest(t):
    states = {(1, ()): 1}
    for child in t:
        new = defaultdict(int)
        for (r, parts), a in states.items():
            for (s, rest), b in forest(child).items():
                other = parts + rest
                new[r, tuple(sorted(other + (s,)))] += a * b
                new[r + s, tuple(sorted(other))] -= a * b
        states = new
    return states

@cache
def cleared_term(lam):
    a = D.copy()
    for s in lam:
        for i in range(s, len(a)):
            a[i] += a[i - s]
        assert not any(a[-s:])
        del a[-s:]
    assert len(a) == 211
    return a

def numerator(code):
    weights = Counter()
    for (r, rest), w in forest(tree(code)).items():
        weights[tuple(sorted((r,) + rest))] += w
    out = [0] * 211
    for lam, w in weights.items():
        for i, x in enumerate(cleared_term(lam)):
            out[i] += w * x
    return out

sample = code_at(1000000)
sample_num = numerator(sample)
for q, f, inv, d in [(3, f3, inv3, d3), (9, f9, inv9, d9)]:
    value = sum(x * pow(q, i, p) for i, x in enumerate(sample_num)) * pow(d, -1, p) % p
    assert value == direct(sample, f, inv)
    if q == 3:
        assert value == int(res[1000000])

exact_equal = 0
for a, b in survivors:
    ca, cb = parentheses(tree(a)), parentheses(tree(b))
    assert ca != cb
    na, nb = numerator(a), numerator(b)
    diff = [x - y for x, y in zip(na, nb)]
    if any(diff):
        print("Separated codes:", ca, cb, "cleared difference, ascending coefficients:", diff)
    else:
        exact_equal += 1
        print("COUNTEREXAMPLE:", ca, cb, "common D_21*P, ascending coefficients:", na)
print("Exact counterexample pairs at order 21:", exact_equal)
```
