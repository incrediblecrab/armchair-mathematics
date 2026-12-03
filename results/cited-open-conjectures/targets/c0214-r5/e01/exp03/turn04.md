```python
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm

# Independent exhaustive extension: compute descent histograms of saturated
# chains, using row-major cell labels. A descent is a move to a smaller row.
n = 13
M = 1 << n
R = n*(n+1)//2
D = lcm(*range(1, R+1))
stride = n+1
parts = [tuple(k for k in range(n, 0, -1) if m >> (k-1) & 1)
         for m in range(M)]
sd = [sum(((1 << a)-1) << (r*stride+r) for r, a in enumerate(p)) for p in parts]
size = list(map(int.bit_count, sd))
assert len(set(sd)) == M

# The complement of the part mask corresponds to reflecting the complement
# of the cell diagram across the antidiagonal. Dual intervals have the same F.
bits = [(1 << (r*stride+c), 1 << ((n-1-c)*stride+n-1-r))
        for r in range(n) for c in range(r, n)]
for m, s in enumerate(sd):
    assert sd[M-1-m] == sum(y for x, y in bits if not s & x)

incoming = [[] for _ in range(M)]
transitions = [[] for _ in range(M)]
extensions = [1] + [0]*(M-1)
edges = 0
for u in range(1, M):
    for r in reversed(range(len(parts[u]))):
        k = parts[u][r]
        if k > 1 and u & (1 << (k-2)):
            continue
        p = u ^ (1 << (k-1))
        if k > 1:
            p |= 1 << (k-2)
        assert sd[u] ^ sd[p] == 1 << (r*stride+r+k-1)
        edges += 1
        # prefix[cut] sums histograms at p whose last row is > r.
        cut = next((e for row, e in reversed(incoming[p]) if row > r), 0)
        transitions[u].append((p, cut, edges))
        incoming[u].append((r, edges))
        extensions[u] += extensions[p]

# Every saturated chain on an interval extends to a full saturated chain
# by adjoining fixed endpoint chains. Thus coefficients cannot carry.
S = extensions[-1].bit_length()
mask = (1 << S)-1
weights = [()] + [tuple((1 if d % 2 == 0 else -1)*(D//(k*comb(k-1,d)))
                       for d in range(k)) for k in range(1, R+1)]
assert all(D % (k*comb(k-1,d)) == 0 for k in range(1,R+1) for d in range(k))

@lru_cache(maxsize=32768)
def scaled_linear(k, packed):
    z = 0
    for w in weights[k]:
        z += w*(packed & mask)
        packed >>= S
        if not packed:
            return z
    raise AssertionError("excess descents")

ones = sum(1 << (r*stride) for r in range(n))
guard = ones << n
def occupied(s):
    return ((s | guard)-ones) & guard

# Counts by outer width, geometry (disconnected / connected few / connected
# many), and sign. Both members of each distinct dual pair are counted.
counts = [[[0]*3 for _ in range(3)] for _ in range(n+1)]
best = [[None]*3 for _ in range(n+1)]
negative = None
for m in range(M//2):
    low = sd[m]
    total = [0]*M
    prefix = [0]*(edges+1)
    total[m] = 1
    dual = M-1-m
    for u in range(m+1, dual+1):
        if sd[u] & low != low:
            continue
        h = 0
        for p, cut, e in transitions[u]:
            v = prefix[cut]
            h += total[p] + ((v << S)-v)
            prefix[e] = h
        assert h
        total[u] = h
        k = size[u]-size[m]
        x = scaled_linear(k, h)
        sign = 1 + (x > 0) - (x < 0)
        s = sd[u] ^ low
        rows = occupied(s)
        bridges = occupied(s & (s >> stride))
        if bridges != rows ^ (1 << (rows.bit_length()-1)):
            group = 0
            assert x == 0
        else:
            lo = (s & ~((s << 1) | (s << stride))).bit_count()
            hi = (s & ~((s >> 1) | (s >> stride))).bit_count()
            group = 2 if min(lo, hi) >= 3 else 1
        pairs = ((m, u),) if u == dual else ((m, u), (M-1-u, dual))
        for a, b in pairs:
            w = b.bit_length()
            counts[w][group][sign] += 1
            if x > 0:
                item = (x, k, a, b)
                if best[w][group] is None or item < best[w][group]:
                    best[w][group] = item
            elif x < 0:
                item = (group != 2, k, a, b, x)
                if negative is None or item < negative:
                    negative = item

for width in (11, 12, 13):
    all_counts = [sum(counts[w][g][z] for w in range(width+1) for g in range(3))
                  for z in range(3)]
    assert sum(all_counts) + (1 << width) == comb(2*width+1, width)
    print("width", width, "nonempty intervals, negative/zero/positive:", all_counts)
    for name, groups in (("connected", (1,2)), ("connected many-corner", (2,))):
        c = [sum(counts[w][g][z] for w in range(width+1) for g in groups)
             for z in range(3)]
        x, k, a, b = min(best[w][g] for w in range(width+1) for g in groups
                         if best[w][g] is not None)
        print(name, c, "least positive", Fraction(x,D),
              "lambda =", parts[b], "mu =", parts[a], "cells", k)
        if width == 11:
            assert c == [0, 0, 852972 if len(groups) == 2 else 365790]

if negative is not None:
    _, k, a, b, x = negative
    interval = [u for u in range(a,b+1) if sd[a] & sd[u] == sd[a]
                and sd[u] & sd[b] == sd[u]]
    ix = {sd[u]: j for j, u in enumerate(interval)}
    E = [(ix[sd[u]^bit], j) for bit, _ in bits for j,u in enumerate(interval)
         if sd[u] & bit and (sd[u]^bit) in ix]
    v = [1] + [0]*(len(interval)-1)
    chains = []
    for _ in range(k):
        w = v.copy()
        for i,j in E:
            w[j] += w[i]
        v = [z-y for z,y in zip(w,v)]
        chains.append(v[-1])
    val = sum(Fraction(c if j%2 else -c, j) for j,c in enumerate(chains,1))
    assert val == Fraction(x,D) < 0
    print("NEGATIVE: lambda, mu, strict-chain counts, linear coefficient:",
          parts[b], parts[a], chains, val)
```
