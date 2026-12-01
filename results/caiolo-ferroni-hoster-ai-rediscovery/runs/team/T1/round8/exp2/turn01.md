```python
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np

A, B, C = 0x00f, 0x0f0, 0x1f00
e = 1 << 13
N = 2 * e

def labels(h):
    return tuple(i + 1 for i in range(13) if h >> i & 1)

def rank_K(h):
    return min(7, min(2, (h & A).bit_count()) +
                  min(3, (h & B).bit_count()) +
                  min(4, (h & C).bit_count()))

rk = [rank_K(h) for h in range(e)]
closure = [h | sum(1 << i for i in range(13)
                   if not h >> i & 1 and rk[h | (1 << i)] == rk[h])
           for h in range(e)]
hyperplanes = sorted((h for h in range(e) if rk[h] == 6 and closure[h] == h),
                     key=labels)
pack = [A | C, B | (7 << 8)]
assert all(h in hyperplanes for h in pack)
for h in hyperplanes:
    if len(pack) == 12:
        break
    if all(rk[h & k] <= 4 for k in pack):
        pack.append(h)
assert all(rk[h & k] <= 4 for h, k in combinations(pack, 2))
print("Hyperplanes of K:", len(hyperplanes), "pack masks:", [hex(h) for h in pack])

def extension_flags(selected):
    selected = set(selected)
    r = np.array(rk + [v + int(v < 7 and cl not in selected)
                       for v, cl in zip(rk, closure)], dtype=np.int8)
    flat = np.ones(N, dtype=bool)
    for i in range(14):
        s = 1 << i
        R = r.reshape(-1, 2*s)
        flat.reshape(-1, 2*s)[:, :s] &= R[:, :s] < R[:, s:]
    levels = [np.flatnonzero(flat & (r == k)) for k in range(8)]
    assert levels[0].tolist() == [0] and levels[7].tolist() == [N-1]

    # Counts for any one rank set are bounded by 14P7, by refining
    # chains to maximal chains and recording their minimum edge labels.
    f = [0]*64
    f[0] = 1
    def visit(last, mask, prefix_sums):
        for k in range(last + 1, 7):
            m = mask | (1 << (k-1))
            ids = levels[k]
            vals = prefix_sums[ids]
            f[m] = int(vals.sum())
            if k < 6:
                z = np.zeros(N, dtype=np.int64)
                z[ids] = vals
                for i in range(14):
                    s = 1 << i
                    a = z.reshape(-1, 2*s)
                    a[:, s:] += a[:, :s]
                visit(k, m, z)
    visit(0, 0, np.ones(N, dtype=np.int64))
    return tuple(f)

def gamma(f):
    beta = list(f)
    for i in range(6):
        for m in range(64):
            if m >> i & 1:
                beta[m] -= beta[m ^ (1 << i)]
    assert min(beta) >= 0
    return tuple(sum(beta[63 ^ s] for s in range(32)
                     if not (s & (s << 1)) and s.bit_count() == j)
                 for j in range(4))

def chow(g):
    return tuple(sum(g[j]*comb(6-2*j, k-j) for j in range(4)
                     if 0 <= k-j <= 6-2*j) for k in range(7))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

f0 = extension_flags([])
g0 = gamma(f0)
single = [extension_flags([h]) for h in pack]
D = [tuple(a-b for a,b in zip(gamma(f), g0)) for f in single]
print("G_free ascending:", g0)
for i,(h,d) in enumerate(zip(pack, D)):
    print(i, hex(h), tuple((h & block).bit_count() for block in (A,B,C)), d)

rows = [g0]
for d in D:
    rows += [tuple(a+b for a,b in zip(g,d)) for g in rows]
discs = [disc(g) for g in rows]
print("selections, distinct G, #disc<=0:", len(rows), len(set(rows)),
      sum(v <= 0 for v in discs))
print("minimum discriminant, first mask, multiplicity:", min(discs),
      hex(discs.index(min(discs))), discs.count(min(discs)))
print("component minima:", tuple(map(min, zip(*rows))))

full = extension_flags(pack)
assert full == tuple(f0[k] + sum(f[k]-f0[k] for f in single) for k in range(64))
assert gamma(full) == rows[-1]
print("Full pack: direct G, H*, discriminant:", rows[-1], chow(rows[-1]), discs[-1])

def scaled(g, q):
    a,b = q.numerator,q.denominator
    return sum(c*a**j*b**(3-j) for j,c in enumerate(g))

def lower(sign, q):
    return sign*scaled(g0,q) + sum(min(0, sign*scaled(d,q)) for d in D)

qs = list(dict.fromkeys([Fraction(-1), Fraction(-1,10), Fraction(-1,8),
                         Fraction(-1,4), Fraction(-1,2)] +
                        [Fraction(-a,b) for b in range(1,33) for a in range(1,17)]))
cuts = next(((p,q) for p in qs if lower(1,p)>0
                    for q in qs if p<q and lower(-1,q)>0), None)
if cuts:
    p,q = cuts
    print("common cuts:", str(p), str(q), "scaled signed minima:", lower(1,p), lower(-1,q))
    assert lower(1,p) == min(scaled(g,p) for g in rows)
    assert lower(-1,q) == min(-scaled(g,q) for g in rows)
else:
    print("No common cuts on grid.")

for m,g in enumerate(rows):
    if discs[m] < 0 or min(g) < 0:
        chosen = [h for i,h in enumerate(pack) if m >> i & 1]
        direct = gamma(extension_flags(chosen))
        assert direct == g
        print("Candidate for verification:", [hex(h) for h in chosen],
              direct, chow(direct), disc(direct))
        break
```
