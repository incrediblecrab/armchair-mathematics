```python
from itertools import product
from functools import cache
from math import comb
from fractions import Fraction

def simplex(d):
    return [(i, j, k) for i in range(d + 1)
            for j in range(d - i + 1) for k in range(d - i - j + 1)]

def flags(k, require_full_support=True):
    endpoints = [(u, v) for n, (u, v) in zip(k, [(0, 1), (1, 2), (2, 0)])
                 for _ in range(n)]
    edges = [(v, h) for h, pair in enumerate(endpoints, 3) for v in pair]
    flats = {}
    F = [0] * 64
    F[0] = int(not require_full_support or sum(k) == 0)
    for f in range(1, 1 << len(edges)):
        p = list(range(3 + sum(k)))
        def root(i):
            while p[i] != i:
                i = p[i]
            return i
        rank = 0
        for e, (u, v) in enumerate(edges):
            if f >> e & 1:
                u, v = root(u), root(v)
                if u != v:
                    p[u] = v
                    rank += 1
        if rank > 6 or any(not (f >> e & 1) and root(u) == root(v)
                            for e, (u, v) in enumerate(edges)):
            continue
        bit = 1 << (rank - 1)
        counts = [1] + [0] * (bit - 1)
        s = (f - 1) & f
        while s:
            if s in flats:
                sb, sc = flats[s]
                for t, n in enumerate(sc):
                    counts[sb | t] += n
            s = (s - 1) & f
        flats[f] = bit, counts
        if not require_full_support or all((f >> (2*h)) & 3 for h in range(sum(k))):
            for t, n in enumerate(counts):
                F[bit | t] += n
    return F

def flag_transform(F):
    h = F.copy()
    for b in (1, 2, 4, 8, 16, 32):
        for m in range(64):
            if m & b:
                h[m] -= h[m ^ b]
    g = [0] * 4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return tuple(g)

K = simplex(6)
Fs = {k: flags(k) for k in K if tuple(sorted(k)) == k}
G = {k: flag_transform(Fs[tuple(sorted(k))]) for k in K}
for k in K:
    if sum(k) == 6:
        assert Fs[tuple(sorted(k))][63] == 64 * 720

def weight(n, k):
    return comb(n[0], k[0]) * comb(n[1], k[1]) * comb(n[2], k[2])

@cache
def gamma(n):
    v = [0]*4
    for k, g in G.items():
        w = weight(n, k)
        for j in range(4):
            v[j] += w * g[j]
    return tuple(v)

n = (2, 2, 2)
F = [sum(weight(n, k)*Fs[tuple(sorted(k))][t] for k in K) for t in range(64)]
assert F == flags(n, False)
assert F[1] == 12 and F[2] == comb(12, 2) and F[4] == comb(12, 3) - 9
assert flag_transform(F) == gamma(n)
print("Unshifted binomial-basis gamma vectors (one per side-permutation orbit):")
for k in sorted(Fs, key=lambda x: (sum(x), x)):
    print(k, G[k])

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chow(g):
    return tuple(sum(g[j]*comb(6-2*j, i-j) for j in range(4)
                     if 0 <= i-j <= 6-2*j) for i in range(7))

for n in [(2, 2, 2), (2, 2, 10), (2, 10, 100), (10, 10, 10)]:
    g = gamma(n)
    print("sample", n, "gamma", g, "H* ascending", chow(g), "discriminant", disc(g))

def newton(values):
    out = values.copy()
    for axis in range(3):
        for base in values:
            if base[axis]:
                continue
            keys = []
            key = list(base)
            while tuple(key) in values:
                keys.append(tuple(key))
                key[axis] += 1
            row = [out[k] for k in keys]
            for k in keys:
                out[k] = row[0]
                row = [b-a for a, b in zip(row, row[1:])]
    return out

# A common pair of rational separators is a smaller certificate than the discriminant.
nodes = {i: gamma(tuple(2+x for x in i)) for i in K}
cols = [newton({i: g[j] for i, g in nodes.items()}) for j in range(4)]
B = {i: tuple(col[i] for col in cols) for i in K}
print("shifted gamma column minima", [min(col.values()) for col in cols])
def eval_scaled(g, num, den):
    return sum(g[j]*num**j*den**(3-j) for j in range(4))

probes = sorted({Fraction(-p,q) for p in range(1, 17) for q in range(1, 65)})
positive, negative = [], []
for t in probes:
    vals = [eval_scaled(g, t.numerator, t.denominator) for g in B.values()]
    if min(vals) > 0:
        positive.append(t)
    if max(vals) < 0:
        negative.append(t)
pairs = [(u, v) for u in positive for v in negative if u < v]
if pairs:
    u, v = min(pairs, key=lambda uv: (sum(abs(t.numerator)+t.denominator for t in uv),
                                      uv[0].denominator+uv[1].denominator))
    print("common separators", u, v)
    for t in (u, v):
        vals = [eval_scaled(g, t.numerator, t.denominator) for g in B.values()]
        print("scaled Newton coefficients at", t, "min", min(vals), "max", max(vals),
              "constant", eval_scaled(B[0,0,0], t.numerator, t.denominator))

# Independently certify the discriminant on the entire unbounded parameter domain.
for ordered in (False, True):
    def params(i):
        u, v, w = i
        return (2+u, 2+u+v, 2+u+v+w) if ordered else (2+u, 2+v, 2+w)
    values = {i: disc(gamma(tuple(sorted(params(i))))) for i in simplex(24)}
    coeffs = newton(values)
    print("discriminant Newton certificate", "ordered" if ordered else "ordinary shift",
          "terms", len(coeffs), "min", min(coeffs.values()), "max", max(coeffs.values()),
          "negative", sum(x < 0 for x in coeffs.values()),
          "zero", sum(x == 0 for x in coeffs.values()),
          "constant", coeffs[0,0,0])
    if min(values.values()) < 0:
        i = min(values, key=values.get)
        print("WITNESS", params(i), gamma(params(i)), chow(gamma(params(i))), values[i])
    if min(coeffs.values()) >= 0 and coeffs[0,0,0] > 0:
        break
```
