```python
from fractions import Fraction
from math import comb, factorial

def chain_histograms(b, h, ps):
    # A mask encodes the positive parts; the interval for p has h <= length <= b-p.
    size = 1 << b
    rows = b - min(ps)
    edges = [[] for _ in range(rows)]
    for v in range(size):
        if not h <= v.bit_count() <= rows:
            continue
        bits = v
        while bits:
            bit = bits & -bits
            bits -= bit
            prev = bit >> 1
            if prev & v:
                continue
            u = v - bit + prev
            if u.bit_count() >= h:
                edges[bits.bit_count()].append((u, v))
    # Row-major cell additions give exactly one path between comparable ideals.
    # Within each row the targets are already in increasing mask order.
    bot = (1 << h) - 1
    tops = {p: size - (1 << p) for p in ps}
    deg = {p: (b*(b+1) - p*(p+1) - h*(h+1)) // 2 for p in ps}
    hist = {p: [0] for p in ps}
    f = [0] * size
    f[bot] = 1
    for k in range(1, max(deg.values()) + 1):
        g = f.copy()
        for row in edges:
            for u, v in row:
                g[v] += g[u]
        f = [x-y for x, y in zip(g, f)]  # (Z-I), not Z
        for p in ps:
            if k <= deg[p]:
                hist[p].append(f[tops[p]])
            else:
                assert f[tops[p]] == 0
    return hist

def scaled_coefficients(C, s):
    # d! times sum_m C[m+s] binom(t-s,m), in ascending monomial order.
    d = len(C) - 1 - s
    a = [C[-1]]
    scale = 1
    for m in range(d-1, -1, -1):
        scale *= m+1
        z = s+m
        a = [scale*C[m+s] - z*a[0]] + [
            a[j-1] - z*a[j] for j in range(1, len(a))
        ] + [a[-1]]
    assert scale == factorial(d) and a[0] == 0 and a[-1] > 0
    return a, scale

def endpoints(b, h, p, s):
    mu, lam = list(range(h, 0, -1)), list(range(b, p, -1))
    if s >= 1:
        mu[0] += 1
    if s == 2:
        lam[-1] -= 1
    return tuple(lam), tuple(mu)

def run(b, h, ps, seed=False):
    results = []
    for p, C in chain_histograms(b, h, ps).items():
        ideal_count = sum(comb(b, r) for r in range(h, b-p+1))
        assert C[1] == 1 and C[2] == ideal_count-2
        linear = []
        npos = 0
        for s in range(3):
            a, scale = scaled_coefficients(C, s)
            assert sum(a) == scale
            at2 = sum(v << j for j, v in enumerate(a))
            assert at2 == (ideal_count-s)*scale
            linear.append(Fraction(a[1], scale))
            npos += sum(v > 0 for v in a[1:])
            if seed:
                print("seed: deletions, degree, F(2), [t]F, positive coefficients:",
                      s, len(a)-1, at2//scale, str(linear[-1]),
                      sum(v > 0 for v in a[1:]), flush=True)
            for j, v in enumerate(a[1:], 1):
                if v < 0:
                    print("NEGATIVE", (b,h,p,s), endpoints(b,h,p,s), "degree", j,
                          "coefficient", Fraction(v,scale), "parent C =", C, flush=True)
                    raise SystemExit
        H = Fraction(0)
        signed = Fraction(0)
        for k in range(2, len(C)):
            H += Fraction(1, k-1)
            signed += (-1)**(k-1) * (k-1) * (H-1) * C[k]
        assert signed == linear[2]
        results.append(((b,h,p), linear, npos, 3*(len(C)-2)))
    return results

run(13, 3, [5], seed=True)
total = []
# Swapping h and p reverses the poset by (i,j) -> (b+1-j,b+1-i).
for b in range(8, 15):
    batch = []
    for h in range(2, (b-4)//2 + 1):
        ps = list(range(h+1, b-h-2))
        if ps:
            batch += run(b, h, ps)
    total += batch
    print("b, triples, positive coefficients, total positive degrees, least two-end linear:",
          b, len(batch), sum(r[2] for r in batch), sum(r[3] for r in batch),
          min((r[1][2], r[0]) for r in batch), flush=True)
print("totals:", len(total), sum(r[2] for r in total), sum(r[3] for r in total))
for s in range(3):
    print("least linear, deletion", s, min((r[1][s], r[0]) for r in total))
for s in (0, 1):
    print("linear falls / ties / rises on peel", s+1,
          [sum((r[1][s+1] > r[1][s]) - (r[1][s+1] < r[1][s]) == sign
               for r in total) for sign in (-1, 0, 1)])
```
