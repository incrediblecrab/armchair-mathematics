```python
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from operator import xor
import numpy as np

def span(ds):
    W = {0}
    for d in ds:
        W |= {x ^ d for x in W}
    return W

def pairing(xs):
    r = len(xs) // 2
    pairs, unused = [], list(range(2*r))
    while len(pairs) < r-1:
        ds = [xs[a] ^ xs[b] for a, b in pairs]
        W = span(ds)
        uv = next(((u, v) for u, v in combinations(unused, 2)
                   if xs[u] ^ xs[v] not in W), None)
        if uv is not None:
            pairs.append(uv)
        else:
            i = next(i for i, (a, b) in enumerate(pairs)
                     if xs[a] ^ xs[unused[0]] not in W)
            a, b = pairs.pop(i)
            W0 = span(ds[:i] + ds[i+1:])
            uv = next((u, v) for u, v in combinations(unused, 2)
                      if xs[u] ^ xs[v] in W0)
            pairs.extend([(a, uv[0]), (b, uv[1])])
        unused = [u for u in unused if u not in uv]
    pairs.append(tuple(unused))
    ds = [xs[a] ^ xs[b] for a, b in pairs]
    W = span(ds[:-1])
    assert len(W) == 2**(r-1)
    if ds[-1] not in W:
        return "basis", pairs, None

    # In the unique relation precisely these indices can be dropped without rank loss.
    J = {i for i in range(r) if span(ds[:i] + ds[i+1:]) == W}
    assert len({xs[a] in W for a, b in pairs}) == 2
    if reduce(xor, xs, 0) == 0:
        assert len(J) == r
        return "zero-total circuit", pairs, W
    i, j = next((i, j) for i in sorted(J) for j in range(r)
                if j not in J and xs[pairs[i][0]] ^ xs[pairs[j][0]] not in W)
    a, b = pairs[i]
    c, d = pairs[j]
    pairs[i], pairs[j] = (a, c), (b, d)
    assert len(span([xs[a] ^ xs[b] for a, b in pairs])) == 2**r
    return "basis after cross-pair", pairs, None

# Every full-affine-rank packet multiset has a frame normalizable to (0,e1,...,er).
for r in range(1, 6):
    frame = (0,) + tuple(1 << j for j in range(r))
    counts = Counter()
    for tail in combinations_with_replacement(range(1 << r), r-1):
        xs = frame + tail
        kind, pairs, W = pairing(xs)
        assert sorted(u for pair in pairs for u in pair) == list(range(2*r))
        assert (kind == "zero-total circuit") == (reduce(xor, xs, 0) == 0)
        counts[kind] += 1
    print("rank", r, "normalized packet multisets:", dict(counts))

# Exhaust all ordered quotient differences, retaining indexed switch multiplicities.
table = Counter()
for odds in product((1, 3), repeat=3):
    hits = Counter(sum(a*b for a, b in zip(odds, bits)) % 4
                   for bits in product(range(2), repeat=3))
    row = tuple(hits[t] for t in range(4))
    assert min(row) > 0
    table[row] += 1
print("C4 quotient: multiplicities at targets 0,1,2,3 -> number of sign patterns:", dict(table))

# End-to-end threshold instance: r=5, k=6. Each mask gives the low coordinate bits.
r, k = 5, 6
low = [0, 1, 19, 17, 6, 2, 18, 26, 12, 3, 5, 7, 8, 9, 10, 16, 20, 21, 22]
g = np.array([[((m >> j) & 1) + 2*(((11*i+3) >> j) & 1) for j in range(r)]
              for i, m in enumerate(low)], dtype=np.int64)
cap = np.array([3]*10 + [1]*9)
assert len(set(low)) == len(low) and sum(cap//3) == 2*r and sum(cap) == 4*k+3*r
target = cap @ g % 4
kind, pairs, W = pairing(low[:2*r])
assert kind == "zero-total circuit"
majority_in_W = sum(m in W for m in low[2*r:])*2 >= len(low)-2*r
extras = [i for i in range(2*r, len(low)) if (low[i] in W) == majority_in_W][:3]
h = next(i for i, (a, b) in enumerate(pairs) if (low[a] in W) != majority_in_W)
a, b = pairs[h]
kept = pairs[:h] + pairs[h+1:]
digits = np.array(list(product(range(4), repeat=r-1)))
K = digits @ np.array([g[v]-g[u] for u, v in kept]) % 4
assert len(set(map(tuple, K))) == 4**(r-1)

seen, cert = set(), None
for bits in product(range(2), repeat=3):
    profile = np.zeros(len(g), dtype=int)
    for u, v in pairs:
        profile[u] = 3
    for bit, e in zip(bits, extras):
        profile[a] -= bit
        profile[e] += bit
    sums = (profile @ g + K) % 4
    seen.update(map(tuple, sums))
    hit = np.flatnonzero((sums == target).all(axis=1))
    if len(hit) and cert is None:
        cert = profile.copy()
        for (u, v), z in zip(kept, digits[hit[0]]):
            cert[u] -= z
            cert[v] += z
assert len(seen) == 4**r and cert is not None
assert np.all((0 <= cert) & (cert <= cap)) and sum(cert) == 3*r
assert np.all((cap-cert) @ g % 4 == 0) and sum(cap-cert) == 4*k

# Independent unrestricted indexed count. Even the total number of subsets is only 2^39.
dp = np.zeros((4*k+1,) + (4,)*r, dtype=np.int64)
dp[(0,)*(r+1)] = 1
for v, c in zip(g, cap):
    for _ in range(c):
        dp[1:] += np.roll(dp[:-1], tuple(v), axis=tuple(range(1, r+1)))
N = int(dp[(4*k,) + (0,)*r])
assert N == int(dp[(3*r,) + tuple(target)])
print("pairs:", pairs, "dropped:", (a, b), "extra indices:", extras)
print("reachable 15-term sums:", len(seen), "sigma(S):", target.tolist())
print("15-term complement profile:", cert.tolist())
print("indexed contribution of profile:", prod(comb(int(c), int(z)) for c, z in zip(cap, cert)))
print("unrestricted N_24:", N)
```
