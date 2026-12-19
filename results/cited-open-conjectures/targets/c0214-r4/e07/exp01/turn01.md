```python
from bisect import bisect_right
from fractions import Fraction
from math import comb, factorial, lcm
from operator import sub

W = 12
FULL = (1 << W) - 1
L = lcm(*range(1, 79))
parts = [tuple(p for p in range(W, 0, -1) if m & (1 << (p-1)))
         for m in range(FULL + 1)]
size = list(map(sum, parts))
order = sorted(range(FULL + 1), key=size.__getitem__)
stride = W + 1
diagram = [sum(((1 << p)-1) << (stride*r + r) for r, p in enumerate(a))
           for a in parts]
guards = sum(1 << (stride*r + W) for r in range(W))
padding = sum(((1 << W)-1) << (stride*r) for r in range(W))

def occupied_rows(x):
    return ((x + padding) & guards).bit_count()

def connected(x):
    # Every occupied row is an interval; consecutive rows meet at a vertical edge.
    return occupied_rows(x) - occupied_rows(x & (x >> stride)) == 1

row_edges = [[] for _ in range(W)]
covers = [[] for _ in order]
for m in order:
    for r, p in enumerate(parts[m]):
        b = 1 << (p-1)
        if not (m & (b >> 1)):
            pred = (m ^ b) | (b >> 1)
            row_edges[r].append((m, pred))
            covers[m].append((r, pred))

def chain_columns(hi, states):
    idx = [-1] * (FULL + 1)
    for j, a in enumerate(states):
        idx[a] = j
    groups = [[(idx[a], idx[b]) for a, b in edges if idx[a] >= 0]
              for edges in reversed(row_edges)]
    ranks = [size[a] for a in states]
    v = [0] * len(states)
    v[-1] = 1
    for k in range(1, size[hi] + 1):
        z = v.copy()
        # Deleting bottom rows first, right to left in each row, gives
        # exactly one deletion path for each comparable pair.
        for edges in groups:
            while edges and edges[-1][0] >= len(v):
                edges.pop()
            for a, b in reversed(edges):
                z[b] += z[a]
        del z[bisect_right(ranks, size[hi] - k):]
        v = list(map(sub, z, v))
        if k == 1:
            assert len(v) == len(states)-1 and all(x == 1 for x in v)
        yield k, v

def descent_certificate(hi, lo):
    n = size[hi] - size[lo]
    bits = factorial(n).bit_length()
    digit = (1 << bits)-1
    by_last = {lo: [(-1, 1)]}
    for a in order:
        if a == lo or diagram[a] & diagram[hi] != diagram[a]:
            continue
        if diagram[a] & diagram[lo] != diagram[lo]:
            continue
        # With row-major labels a descent occurs exactly when the row decreases.
        by_last[a] = [
            (r, sum(q << (bits if s > r else 0) for s, q in by_last[b]))
            for r, b in covers[a] if b in by_last
        ]
    h = sum(q for _, q in by_last[hi])
    assert h >> (bits*n) == 0
    desc = [(h >> (bits*d)) & digit for d in range(n)]
    chains = [sum(hd * comb(n-1-d, n-k) for d, hd in enumerate(desc) if hd)
              for k in range(1, n+1)]
    slope = sum(Fraction((-1)**d * hd, n * comb(n-1, d))
                for d, hd in enumerate(desc) if hd)
    return chains, slope

counts = [[0, 0, 0], [0, 0, 0]]  # disconnected/connected; negative/zero/positive
minimum, minimizers = None, []
stair_chains = []
for hi in range(1 << (W-1), FULL + 1):
    top = diagram[hi]
    states = [a for a in order if diagram[a] & top == diagram[a]]
    assert states[-1] == hi
    scaled = [0] * len(states)
    for k, v in chain_columns(hi, states):
        weight = (L // k) * (1 if k % 2 else -1)
        scaled[:len(v)] = [s + weight*x for s, x in zip(scaled, v)]
        if hi == FULL:
            stair_chains.append(v[0])

    negatives = []
    for j, lo in enumerate(states[:-1]):
        c = connected(top ^ diagram[lo])
        s = scaled[j]
        counts[c][1 + (s > 0) - (s < 0)] += 1
        if c and (minimum is None or s < minimum):
            minimum, minimizers = s, []
        if c and s == minimum:
            minimizers.append((parts[hi], parts[lo]))
        if s < 0:
            negatives.append((j, lo))

    if negatives:
        vectors = {j: [] for j, _ in negatives}
        for k, v in chain_columns(hi, states):
            for j, lo in negatives:
                if k <= size[hi] - size[lo]:
                    vectors[j].append(v[j])
        for j, lo in negatives:
            other, slope = descent_certificate(hi, lo)
            assert other == vectors[j] and slope == Fraction(scaled[j], L)
            print("NEGATIVE: lambda, mu, (c_1,...,c_n), slope:",
                  parts[hi], parts[lo], vectors[j], slope, flush=True)

    if hi == FULL:
        stair_scaled = scaled[0]
    if (hi+1) % 512 == 0:
        print("upper endpoints finished:", hi+1-(1 << (W-1)),
              "proper intervals:", sum(map(sum, counts)), flush=True)

total = sum(map(sum, counts))
expected = comb(2*W+1, W) - comb(2*W-1, W-1) - (1 << (W-1))
assert total == expected
other, stair_slope = descent_certificate(FULL, 0)
assert other == stair_chains and stair_slope == Fraction(stair_scaled, L)
benchmark = Fraction(2**W, W*comb(2*W, W))
print("total / independent expected:", total, expected)
print("negative, zero, positive -- disconnected:", counts[0], "connected:", counts[1])
print("minimum connected slope:", Fraction(minimum, L))
print("all connected minimizers (lambda, mu):", minimizers)
print("full staircase slope from chains and descents:", stair_slope,
      "benchmark:", benchmark, "scaled integer:", stair_scaled, "LCM:", L)
```
