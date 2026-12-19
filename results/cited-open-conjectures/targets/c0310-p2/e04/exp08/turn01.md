```python
from functools import lru_cache
from itertools import permutations
from math import comb, prod

H = 8
weights = (0, 1, 4, 8)
one = (1,) + (0,) * H

@lru_cache(None)
def entry(n, B, s):
    # B^n f_n(s(1+u)/B), through u^8
    p = list(one)
    for h in range(1, n + 1):
        a, b = B * (n + 1 - h) + s * h, s * h
        for j in range(min(H, h), 0, -1):
            p[j] = a * p[j] + b * p[j-1]
        p[0] *= a
    return tuple(p)

def madd(out, f, g):
    for i, x in enumerate(f):
        if x:
            for j in range(H + 1 - i):
                out[i+j] += x * g[j]

def dot(row, col):
    out = [0] * (H + 1)
    for f, g in zip(row, col):
        madd(out, f, g)
    return out

def neg(p):
    return tuple(-x for x in p)

def detjet(A):
    # Berkowitz recursion over Z[u]/(u^9); no pivot assumptions.
    r = len(A)
    p = [one]
    for a in range(r-1, -1, -1):
        m = r - a - 1
        kernel = [one, neg(A[a][a])]
        R = A[a][a+1:]
        M = [row[a+1:] for row in A[a+1:]]
        v = [row[a] for row in A[a+1:]]
        for k in range(m):
            kernel.append(neg(dot(R, v)))
            if k + 1 < m:
                v = [dot(row, v) for row in M]
        out = [[0] * (H + 1) for _ in range(m + 2)]
        for i, f in enumerate(kernel):
            for j, g in enumerate(p[:m+2-i]):
                madd(out[i+j], f, g)
        p = out
    return neg(p[-1]) if r % 2 else p[-1]

def direct_small(I, J):
    # Independent Leibniz expansion in the original monomial basis.
    D = sum(I) + sum(J)
    c = [0] * (D + 1)
    for perm in permutations(range(len(I))):
        sign = (-1)**sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        p = [sign]
        for i, v in zip(I, perm):
            n = i + J[v]
            for h in range(1, n + 1):
                p = [x * (n + 1 - h) + y * h
                     for x, y in zip(p + [0], [0] + p)]
        c = [x + y for x, y in zip(c, p)]
    return c

cases = []
for B in (2, 4, 8, 16):
    L = B + 1
    for m in range(2, 6):
        I = [h*L + v for h in range(m) for v in (0, 1)]
        J = [h*L + L-2 + v for h in range(m) for v in (0, 1)]
        cases.append(("pairs", B, m, I, J))
for r in (6, 9, 12):
    for B in (8, 16, 32, 64):
        if B >= r:
            I = list(range(r))
            J = [(B+1) * (1, 2, 4)[v//(r//3)] - r + v for v in I]
            cases.append(("anti", B, r, I, J))

stats, worst, negatives = {}, {}, []
for fam, B, par, I, J in cases:
    D = sum(I) + sum(J)
    jets = []
    for s in (1, -1):
        A = [[entry(i+j, B, s) for j in J] for i in I]
        if s == -1:
            for u, row in enumerate(A):
                for v, f in enumerate(row):
                    expected_zero = (u+v)%2 == 1 if fam == "pairs" else u+v == par-1
                    assert (f[0] == 0) == expected_zero
        jets.append(detjet(A))
    plus, minus = jets
    if (fam, B, par) == ("pairs", 2, 2):
        c = direct_small(I, J)
        for s, jet in zip((1, -1), jets):
            assert all(jet[d] == sum(s**k * comb(k, d) * c[k] * B**(D-k)
                                     for k in range(d, D+1)) for d in range(H+1))
        print("Small case:", I, J, "D =", D, "min(c) =", min(c))
    for d in weights:
        assert (plus[d] - minus[d]) % 2 == 0
        buckets = ((plus[d]+minus[d])//2, (plus[d]-minus[d])//2)
        key = fam, d
        counts = stats.setdefault(key, [0, 0, 0])
        for e, val in enumerate(buckets):
            counts[(val > 0) - (val < 0) + 1] += 1
            if val < 0:
                negatives.append((fam, B, par, I, J, D, d, e))
        if (fam, B, par) == ("pairs", 2, 2):
            print("  d, even, odd:", d, *buckets)
        if plus[d] > 0:
            x, y = abs(minus[d]), plus[d]
            old = worst.get(key)
            if old is None or x * old[1] > old[0] * y:
                worst[key] = (x, y, B, par)
    print("done", fam, B, par, D, flush=True)

for key in sorted(stats):
    x, y, B, par = worst[key]
    if x:
        k = x.bit_length() - y.bit_length()
        k -= (x << max(0, -k)) < (y << max(0, k))
    else:
        k = "-infinity"
    print(key, "negative/zero/positive buckets:", stats[key],
          "max |even-odd|/(even+odd) at (B,param):", (B, par),
          "floor(log2 ratio):", k)
print("Negative buckets to refine:", negatives)
```
