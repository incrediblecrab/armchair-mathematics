```python
from itertools import combinations
from math import comb
import numpy as np

# Sites 0..4 are spokes e_i; sites 5+i are rims e_i+e_(i+1).
sites = tuple(range(10))
binary = tuple(1 << i for i in range(5))
binary += tuple(binary[i] ^ binary[(i + 1) % 5] for i in range(5))
D5 = []
for sign in (1, -1):
    for shift in range(5):
        spokes = tuple((shift + sign*i) % 5 for i in range(5))
        rims = tuple(5 + (shift + sign*i - (sign == -1)) % 5 for i in range(5))
        D5.append(spokes + rims)

# Local count vectors: six triples followed by four singletons.
caps = (3,)*6 + (1,)*4
C = np.indices(tuple(m+1 for m in caps), dtype=np.int16).reshape(10, -1).T
C = C[C.sum(axis=1) == 12]
W = np.prod(np.array([1, 3, 3, 1], dtype=np.int64)[C[:, :6]], axis=1)
assert int(W.sum()) == comb(22, 12)

# Translating all labels preserves 12-sums; fix a_9=0. Each normalized
# labeling represents exactly three of the requested 3^10 base labelings.
powers = 3**np.arange(9, dtype=np.int64)
size = 3**9

def fourier_counts(keys, u, v, total):
    # Input and output are exact Eisenstein integers p+q*w, w^2=-1-w.
    p = np.zeros(size, dtype=np.int64)
    q = np.zeros_like(p)
    np.add.at(p, keys, u)
    np.add.at(q, keys, v)
    for stride in powers:
        x = p.reshape(-1, 3, stride)
        y = q.reshape(-1, 3, stride)
        P, Q = np.empty_like(x), np.empty_like(y)
        x0, x1, x2 = x[:, 0], x[:, 1], x[:, 2]
        y0, y1, y2 = y[:, 0], y[:, 1], y[:, 2]
        P[:, 0], Q[:, 0] = x0+x1+x2, y0+y1+y2
        P[:, 1], Q[:, 1] = x0-y1+y2-x2, y0+x1-y1-x2
        P[:, 2], Q[:, 2] = x0+y1-x1-y2, y0-x1+x2-y2
        p, q = P.ravel(), Q.ravel()
    numerator = total + 2*p - q
    assert np.all(numerator % 3 == 0)
    counts = numerator // 3
    assert counts.min() >= 0 and counts.max() <= total
    return counts

patterns = {"mono": (0,0,0), "001": (0,0,1), "012": (0,1,2)}
local = {}
for name, offsets in patterns.items():
    h = np.zeros((4, 3), dtype=np.int64)
    for j in range(4):
        for subset in combinations(range(3), j):
            h[j, sum(offsets[i] for i in subset) % 3] += 1
    local[name] = h

def get_labels(index):
    return tuple(int(index // s % 3) for s in powers) + (0,)

def terms_for(T, marked, name, labels):
    return [(binary[i], (labels[i]+d) % 3)
            for i in sites
            for d in (patterns[name] if i == marked else
                      (0,0,0) if i in T else (0,))]

def direct(terms):
    dp = np.zeros((13,32,3), dtype=np.int64)
    dp[0,0,0] = 1
    for b, t in terms:
        take = np.roll(dp[:-1][:, np.arange(32) ^ b, :], t, axis=2)
        dp[1:] += take
    return tuple(map(int, dp[12,0]))

best = {name: None for name in patterns}
coverage = {name: 0 for name in patterns}
classes = {name: 0 for name in patterns}
largest_local_min = {name: 0 for name in patterns}
min_hits = {name: 0 for name in patterns}
seen = set()

for T in combinations(sites, 6):
    orbit = {tuple(sorted(g[i] for i in T)) for g in D5}
    if T != min(orbit):
        continue
    order = T + tuple(i for i in sites if i not in T)
    xor = np.bitwise_xor.reduce((C & 1)*np.array([binary[i] for i in order]), axis=1)
    c = C[xor == 0][:, np.argsort(order)]
    w = W[xor == 0]
    keys = (c[:, :9] % 3) @ powers
    total = int(w.sum())
    for marked in (-1,) + T:
        joint = {(tuple(sorted(g[i] for i in T)), -1 if marked == -1 else g[marked])
                 for g in D5}
        if (T, marked) != min(joint):
            continue
        assert not (seen & joint)
        seen.update(joint)
        for name in (("mono",) if marked == -1 else ("001", "012")):
            if marked == -1:
                u, v = w, np.zeros_like(w)
            else:
                h = local[name][c[:, marked]]
                factor, remainder = np.divmod(w, h.sum(axis=1))
                assert not np.any(remainder)
                u, v = factor*(h[:,0]-h[:,2]), factor*(h[:,1]-h[:,2])
            N = fourier_counts(keys, u, v, total)
            idx = int(N.argmin())
            low = int(N[idx])
            for probe in (idx, 13721):
                d = direct(terms_for(T, marked, name, get_labels(probe)))
                assert d[0] == N[probe] and sum(d) == total
            coverage[name] += len(joint)
            classes[name] += 1
            largest_local_min[name] = max(largest_local_min[name], low)
            hits = 3 * len(joint) * int(np.count_nonzero(N == low))
            if best[name] is None or low < best[name][0]:
                best[name] = (low, T, marked, get_labels(idx))
                min_hits[name] = hits
            elif low == best[name][0]:
                min_hits[name] += hits

assert coverage == {"mono": 210, "001": 1260, "012": 1260}
for name in patterns:
    low, T, marked, labels = best[name]
    terms = terms_for(T, marked, name, labels)
    print(name, "placement_orbits", classes[name], "placements", coverage[name],
          "base_parameter_tuples", coverage[name]*3**10,
          "range_of_placement_minima", (low, largest_local_min[name]),
          "parameter_tuples_attaining_global_min", min_hits[name])
    print("  tripled", T, "marked", marked, "base_labels", labels,
          "DP_counts_at_binary_zero_by_ternary_residue", direct(terms))
    if low == 0:
        print("  22 CRT terms (five-bit mask, ternary residue):", terms)
```
