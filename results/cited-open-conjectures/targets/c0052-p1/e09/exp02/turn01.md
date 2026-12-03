```python
from functools import cache
from itertools import permutations
from math import comb, prod
from collections import defaultdict

suffixes = ((4, 1, 3), (3, 1, 4))
tests = []
for r in (3, 4):
    for s in range(-4 + r - 1, 4 - r + 2):
        tests.append((f"D{r}", s, tuple(range(r)), tuple(range(r))))
for s in (-1, 0):
    tests.append(("skew", s, (0, 1, 4), (0, 2, 3)))

@cache
def splits(r):
    return [(x, y, r-x-y) for x in range(r+1) for y in range(r-x+1)]

def transition(b, h):
    d, o = zip(*[(comb(v+k, k), comb(v+k-1, k-1) if k else 0)
                 for v, k in zip(b, h)])
    return (prod(d) - d[0]*o[1]*o[2] - o[0]*d[1]*o[2]
            - o[0]*o[1]*d[2] - 2*prod(o))

@cache
def signed_perms(r):
    return [(p, (-1)**sum(p[i] > p[j] for i in range(r) for j in range(i+1, r)))
            for p in permutations(range(r))]

def minor(a, s, rows, cols):
    return sum(sign * prod(a[s+x-cols[j]] for x, j in zip(rows, p))
               for p, sign in signed_perms(len(rows)))

def windows(n):
    m = 6*n
    centers = (2*n, n, 3*n)
    bounds = ((-4, 4), (-8, 8), (-4, 12))

    # One-block coefficient for reduced indices (i,j,k):
    # 2m (m+i)!/((2i+1)!(m-i-1)!) *
    # product_{v=j,k} (m+v-1)!/((2v)!(m-v)!).
    # In each coordinate take the smallest numerator factorial and
    # largest denominator factorials over the window as a common factor.
    @cache
    def factor(axis, delta):
        c = centers[axis]
        lo, hi = bounds[axis]
        assert lo <= delta <= hi
        v, w, z = (0, 1, -1) if axis == 0 else (-1, 0, 0)
        return (prod(range(m+c+lo+v+1, m+c+delta+v+1))
                * prod(range(2*(c+delta)+w+1, 2*(c+hi)+w+1))
                * prod(range(m-c-delta+z+1, m-c-lo+z+1)))

    norm = prod(factor(axis, 0) for axis in range(3))
    if n == 12:
        b0 = (4*n+1, 2*n, 6*n)
        raw0 = transition(b0, tuple(m-c for c in centers))
        assert raw0 > 0

    @cache
    def back(word, b):
        if not word:
            assert tuple(v % 2 for v in b) == (1, 0, 0)
            ijk = tuple(v//2 for v in b)
            assert sum(ijk) == m
            val = prod(factor(axis, v-c) for axis, (v, c) in enumerate(zip(ijk, centers)))
            if n == 12:
                raw = transition(b, tuple(m-v for v in ijk))
                assert raw*norm == raw0*val
            return val
        r = word[-1]
        return sum(transition(b, h) *
                   back(word[:-1], tuple(v-r+2*k for v, k in zip(b, h)))
                   for h in splits(r))

    result = {w: {s: back(w, (4*n+1, 2*(n+s), 6*n+8-2*s))
                  for s in range(-4, 5)} for w in suffixes}
    back.cache_clear()
    # a[s]/norm is exactly a_(n+s) divided by the positive central
    # one-block coefficient, with the same scaling for both suffixes.
    return result, norm

samples = defaultdict(list)
signs = defaultdict(lambda: [0, 0, 0])
endpoint_ratios = {}
first_failure = None

# Per axis the factorial-ratio polynomial has degree 2*(hi-lo),
# independent of delta. Total degree 80. The suffix adds at most 8,
# since each transition determinant has degree at most sum(h)=r.
degree = 88
for n in range(12, 12 + 4*degree + 2):
    win, norm = windows(n)
    for w, a in win.items():
        assert min(a.values()) > 0 and norm > 0
        for name, s, rows, cols in tests:
            key = (w, name, s)
            val = minor(a, s, rows, cols)
            samples[key].append(val)
            if n <= 128:
                signs[w][(val > 0) - (val < 0) + 1] += 1
            if val < 0 and first_failure is None:
                first_failure = (n, key, val, norm**len(rows))
            if s == 0 and n in (12, 128):
                diag = prod(a[x-y] for x, y in zip(rows, cols))
                endpoint_ratios[w, name, n] = (10**18 * val)//diag

print("12..128 counts (negative, zero, positive):", dict(signs))
print("first negative (n, key, normalized numerator, denominator):", first_failure)
print("floor(10^18 * central minor / product of diagonal entries):", endpoint_ratios)

# Exact tail certificate in the basis binom(n-12,k). One extra
# difference beyond the proved degree bound must vanish identically.
for w in suffixes:
    for name, s, rows, cols in tests:
        bound = len(rows)*degree
        col = samples[w, name, s][:bound+2]
        newton = []
        while col:
            newton.append(col[0])
            col = [y-x for x, y in zip(col, col[1:])]
        assert newton[-1] == 0
        nz = [k for k, v in enumerate(newton) if v]
        neg = [k for k, v in enumerate(newton) if v < 0]
        print(w, name, s, "degree", max(nz), "positive differences",
              sum(v > 0 for v in newton), "negative orders", neg,
              "positive constant", newton[0] > 0)
```
