```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

A, B, C = 0x00f, 0x0f0, 0xf00
p, e = 1 << 12, 1 << 13

def inspect_rank(r):
    m = np.arange(len(r))
    n = (len(r) - 1).bit_length()
    assert r[0] == 0 and r[-1] == 7
    cl = m.copy()
    for i in range(n):
        b = 1 << i
        inc = r[m | b] - r
        assert np.all((0 <= inc) & (inc <= 1))
        for j in range(i + 1, n):
            assert np.all(inc >= inc[m | (1 << j)])
        cl[inc == 0] |= b
    assert np.array_equal(cl[cl], cl) and np.array_equal(r[cl], r)
    return cl, m[cl == m]

def modular_cut(r, flats, seeds):
    up = np.zeros(len(r), dtype=bool)
    up[list(seeds)] = True
    while True:
        b = 1
        while b < len(up):
            v = up.reshape(-1, 2*b)
            v[:, b:] |= v[:, :b]
            b *= 2
        k = flats[up[flats]]
        forced = set()
        for start in range(0, len(k), 64):
            u = k[start:start+64, None]
            meet = u & k
            missing = ~up[meet]
            mod = r[u] + r[k] == r[meet] + r[u | k]
            forced.update(map(int, np.unique(meet[missing & mod])))
        if not forced:
            mins = []
            for f in sorted(map(int, k), key=lambda x: int(r[x])):
                if not any((g & f) == g for g in mins):
                    mins.append(f)
            return k, tuple(sorted(mins))
        up[list(forced)] = True

def extend(r, cl, flats, k):
    in_cut = np.zeros(len(r), dtype=bool)
    in_cut[k] = True
    newrank = np.concatenate((r, r + (~in_cut[cl])))
    newcl, newflats = inspect_rank(newrank)
    # Independent flat-list check by the modular-cut upper-cover criterion.
    has_cut_cover = np.zeros(len(flats), dtype=bool)
    bit = 1
    while bit < len(r):
        has_cut_cover |= ((flats & bit) == 0) & in_cut[cl[flats | bit]]
        bit *= 2
    expected = np.concatenate((flats[~in_cut[flats]],
                               flats[in_cut[flats] | ~has_cut_cover] | len(r)))
    assert np.array_equal(np.sort(expected), newflats)
    return newrank, newcl, newflats

r0 = np.array([min(7, m.bit_count()) for m in range(p)], dtype=np.int16)
cl0, flats0 = inspect_rank(r0)
k0, mins0 = modular_cut(r0, flats0, (A, B, C))
assert mins0 == (A, B, C)
r1, cl1, flats1 = extend(r0, cl0, flats0, k0)

def split(x):
    return ((x & 15).bit_count(), (x >> 4).bit_count())

def orbit(xs):
    if len(xs) == 1:
        return (1, tuple(sorted(split(xs[0]))))
    def signature(x, y):
        return tuple(sorted(((x & m).bit_count(), (y & m).bit_count(),
                             (x & y & m).bit_count()) for m in (15, 240)))
    x, y = xs
    return (2, min(signature(x, y), signature(y, x)))

cross = [x for x in range(256) if x.bit_count() in (4, 5)
         and all(1 <= i <= 3 for i in split(x))]
configs = [(x,) for x in cross] + [(x,y) for x,y in combinations(cross, 2)
                                    if (x | y) == 255]
reps, weights = {}, Counter()
for xs in configs:
    key = orbit(xs)
    reps.setdefault(key, xs)
    weights[key] += 1
print("labeled configurations and block orbits by number of cross seeds:",
      Counter(map(len, configs)), Counter(k[0] for k in reps), flush=True)

def gamma_from_flags(n, levels):
    f = [1] * 64
    below = {0: np.ones(n, dtype=np.int64)}
    for mask in range(1, 64):
        j = mask.bit_length()
        prev = mask ^ (1 << (j-1))
        ends = below[prev][levels[j]]
        f[mask] = int(ends.sum())
        if j < 6:
            z = np.zeros(n, dtype=np.int64)
            z[levels[j]] = ends
            b = 1
            while b < n:
                v = z.reshape(-1, 2*b)
                v[:, b:] += v[:, :b]
                b *= 2
            below[mask] = z
    h = f.copy()
    for j in range(6):
        for s in range(64):
            if s & (1 << j):
                h[s] -= h[s ^ (1 << j)]
    assert min(h) >= 0
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return tuple(g)

def chow_flat_recursion(levels):
    # Propositions 4.6 and 4.7; direct flat incidences, not flag numbers.
    aug = [np.ones((1,1), dtype=np.int64)]
    for i in range(1, 8):
        out = np.zeros((len(levels[i]), i+1), dtype=np.int64)
        for j in range(i):
            gap = i-j
            small = levels[j]
            inc = csr_matrix((levels[i][:,None] & small) == small)
            totals = inc @ aug[j]
            for shift in range(gap+1):
                out[:,shift:shift+j+1] -= (-1)**gap * totals
        aug.append(out)
    H = np.zeros(8, dtype=np.int64)
    for j in range(8):
        H[7-j:] += (-1)**(7-j) * aug[j].sum(axis=0)
    assert H[7] == 0
    return tuple(map(int, H[:7]))

def discriminant(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def closest_gaps(g):
    # Isolate positive root magnitudes; bound both min additive gap and min ratio.
    y = sp.Symbol("y")
    pol = sp.Poly(sum(v*(-y)**i for i,v in enumerate(g)), y)
    iv = pol.intervals(eps=sp.Rational(1,10**12))
    assert len(iv) == 3 and all(m == 1 and lo > 0 for (lo,hi),m in iv)
    iv = [pair for pair,m in iv]
    adds = [(lo2-hi1, hi2-lo1) for (lo1,hi1),(lo2,hi2) in zip(iv,iv[1:])]
    ratios = [(lo2/hi1, hi2/lo1) for (lo1,hi1),(lo2,hi2) in zip(iv,iv[1:])]
    return tuple((min(a for a,b in arr), min(b for a,b in arr))
                 for arr in (adds, ratios))

results, rejected = {}, {}
for key, xs in reps.items():
    seeds = [A | p] + [x << 4 for x in xs]
    assert all(cl1[s] == s for s in seeds)
    k, mins = modular_cut(r1, flats1, seeds)
    label = "+".join(f"{x:02x}" for x in xs)
    if len(mins) == 1 or min(int(r1[m]) for m in mins) <= 1:
        rejected[key] = (len(mins), min(int(r1[m]) for m in mins))
        print(label, "rejected; minimum generators", list(map(hex,mins)))
        continue
    r2, cl2, flats2 = extend(r1, cl1, flats1, k)
    levels = [flats2[r2[flats2] == j] for j in range(8)]
    g = gamma_from_flags(len(r2), levels)
    H = chow_flat_recursion(levels)
    expanded = tuple(sum(g[i]*comb(6-2*i,j-i) for i in range(4)
                         if 0 <= j-i <= 6-2*i) for j in range(7))
    assert H == expanded
    D = discriminant(g)
    gaps = closest_gaps(g) if D > 0 and min(g) > 0 else None
    results[key] = (g, D, gaps)
    print(label, "weight", weights[key], "min_generators_13bit", list(map(hex,mins)),
          "cut_size", len(k), "flat_counts", list(map(len,levels)),
          "G", g, "disc", D, "H*", H, flush=True)

if results:
    gs = sorted(set(g for g,D,gaps in results.values()))
    print("surviving orbits", len(results), "labeled", sum(weights[k] for k in results),
          "distinct G", len(gs), "rejected orbits", len(rejected))
    def ev(g,q):
        return sum(a*(-q)**i for i,a in enumerate(g))
    grid = [Fraction(2)**i for i in range(-14, 11)]
    sep = next(((s,t) for s,t in combinations(grid,2)
                if max(ev(g,s) for g in gs) < 0 and min(ev(g,t) for g in gs) > 0),
               None)
    if sep:
        s,t = sep
        print("common interior cuts", -s,-t,
              "min(a), min(-den(s)^3 G(-s)), min(den(t)^3 G(-t)), min(d):",
              min(g[0] for g in gs), min(-s.denominator**3 * ev(g,s) for g in gs),
              min(t.denominator**3 * ev(g,t) for g in gs), min(g[3] for g in gs))
    def direction(u,v):
        return "down" if u[1] < v[0] else "up" if u[0] > v[1] else "unresolved"
    for key,(g,D,gaps) in results.items():
        if key[0] != 2 or gaps is None:
            continue
        xs = reps[key]
        for x in xs:
            ctl = orbit((x,))
            if ctl not in results or results[ctl][2] is None:
                continue
            g0,D0,gaps0 = results[ctl]
            print("pair", tuple(map(hex,xs)), "vs single", hex(reps[ctl][0]),
                  "raw_disc_change", D-D0, "min_gap/min_ratio",
                  ["equal" if g == g0 else direction(u,v) for u,v in zip(gaps,gaps0)])
```
