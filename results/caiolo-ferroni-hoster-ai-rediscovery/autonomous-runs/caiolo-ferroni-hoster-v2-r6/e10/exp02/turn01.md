```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from sympy import Poly, symbols, oo

# Bits 0..7: consecutive Vamos pairs A,B,C,D; bits 8..11 and 12..14: the two lines.
E = (1 << 15) - 1
pairs = (3, 12, 48, 192)
ch = {a | b for a, b in combinations(pairs, 2)} - {48 | 192}

def product_rank(m):
    v = m & 255
    return (min(4, v.bit_count()) - (v in ch)
            + min(2, ((m >> 8) & 15).bit_count())
            + min(2, (m >> 12).bit_count()))

rank = list(map(product_rank, range(E + 1)))
flats = [[] for _ in range(9)]
for m, r in enumerate(rank):
    missing = E ^ m
    while missing:
        bit = missing & -missing
        if rank[m | bit] == r:
            break
        missing ^= bit
    else:
        flats[r].append(m)

old = flats[5]
blocks = flats[6] + flats[7]
print("P flat counts by rank:", list(map(len, flats)))
assert len(blocks) == 377

# Flag counts indexed by subsets of ranks 1..4. Each nonempty flag has a unique last flat.
ends = {}
def inside(m):
    f = [1] + [0] * 15
    for z, row in ends.items():
        if z & m == z:
            for t, n in row:
                f[t] += n
    return f

for r in range(1, 5):
    for m in flats[r]:
        ends[m] = [(t | (1 << (r-1)), n) for t, n in enumerate(inside(m)) if n]

def gamma(f):
    b = f.copy()
    for bit in (1, 2, 4, 8, 16):
        for t in range(32):
            if t & bit:
                b[t] -= b[t ^ bit]
    g = [0, 0, 0]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += b[31 ^ s]
    return tuple(g)

# A coatom contributes precisely the flags containing rank 5.
co = {m: gamma([0]*16 + inside(m)) for m in old + blocks}
fixed = gamma(inside(E) + [0]*16)
base = tuple(fixed[k] + sum(co[m][k] for m in old) for k in range(3))
delta = {}
for m in blocks:
    swallowed = [z for z in old if z & m == z]
    delta[m] = tuple(co[m][k] - sum(co[z][k] for z in swallowed) for k in range(3))

def orbit(m):
    a, b, c, d = [(m & p).bit_count() for p in pairs]
    return (*sorted((a,b)), *sorted((c,d)),
            ((m >> 8) & 15).bit_count(), (m >> 12).bit_count())

blocks.sort(key=lambda m: (orbit(m), m))
types = sorted(set(map(orbit, blocks)))
tid = {t: i for i, t in enumerate(types)}
bt = [tid[orbit(m)] for m in blocks]
groups = [0] * len(types)
dt = {}
for i, m in enumerate(blocks):
    t = bt[i]
    groups[t] |= 1 << i
    assert dt.setdefault(t, delta[m]) == delta[m]

# Test compatibility on the actual labeled masks BEFORE aggregating by type.
N = len(blocks)
later = [sum(1 << j for j in range(i+1, N) if rank[m & blocks[j]] <= 4)
         for i, m in enumerate(blocks)]
later_by_type = [[(t, v & group) for t, group in enumerate(groups) if v & group]
                 for v in later]
counts = Counter()
witness = {}
def record(key, masks, n=1):
    counts[key] += n
    witness.setdefault(key, masks)

record((), ())
for i, m in enumerate(blocks):
    record((bt[i],), (m,))
    v = later[i]
    while v:
        bit = v & -v
        v ^= bit
        j = bit.bit_length() - 1
        key = (bt[i], bt[j])
        masks = (m, blocks[j])
        record(key, masks)
        for t, js in later_by_type[j]:
            ks = later[i] & js
            if ks:
                k = (ks & -ks).bit_length() - 1
                record(key + (t,), masks + (blocks[k],), ks.bit_count())

def evaluate(key):
    return tuple(base[k] + sum(dt[t][k] for t in key) for k in range(3))

best = {}
totals = Counter()
bad = 0
for key, n in counts.items():
    g = evaluate(key)
    a, b, c = g
    assert min(g) > 0
    ratio = Fraction(b*b, 4*a*c)
    masks = tuple(sorted(witness[key]))
    ranks = tuple(sorted(rank[m] for m in masks))
    categories = ["overall", f"k={len(key)}", f"ranks={ranks}"]
    if len(key) >= 2:
        categories += ["mixed block orbits" if len(set(key)) > 1 else "same block orbit"]
        if len(set(dt[t] for t in key)) > 1:
            categories.append("mixed gamma changes")
    if ratio < 1:
        bad += n
    for label in categories:
        totals[label] += n
        item = (ratio, masks, g)
        if label not in best or item < best[label]:
            best[label] = item

print("block orbits:", len(types), "distinct single-block changes:", len(set(dt.values())))
for label, (ratio, masks, g) in best.items():
    print(label, "count", totals[label], "min R", ratio, "approx", round(float(ratio), 8),
          "masks", [hex(m) for m in masks], "gamma", g)
print("negative-discriminant selections:", bad)

# Independently invert the reduced, sign-twisted reversed characteristic kernel.
def invert(masks):
    coatoms = [z for z in old if not any(z & m == z for m in masks)] + list(masks)
    assert all(sum(z & m == z for m in coatoms) == 1 for z in old)
    levels = flats[:5] + [coatoms, [E]]
    elements = [z for level in levels for z in level]
    rr = {z: r for r, level in enumerate(levels) for z in level}
    up = {s: [w for w in elements[i+1:] if s & w == s]
          for i, s in enumerate(elements)}
    H = {E: (1,)}
    for s in reversed(elements[:-1]):
        rs = rr[s]
        h = [0] * (6-rs)
        bins = {w: [0]*(rr[w]-rs+1) for w in up[s]}
        for w in up[s]:
            bins[w][0] = 1  # mu(s,s)
        for w in up[s]:
            d = rr[w] - rs
            p = bins[w]
            mu = -sum(p)
            p[d] = mu  # p now contains chi_rev(s,w), in ascending order
            for z in up[w]:
                bins[z][d] += mu
            prefix = 0
            for j in range(d):
                prefix += p[j]
                q = prefix if d % 2 else -prefix  # coefficient after sign and /(x-1)
                for k, v in enumerate(H[w]):
                    h[j+k] += q*v
        H[s] = tuple(h)
    return H[0], list(map(len, levels))

ratio, masks, g = best["overall"]
h, sizes = invert(masks)
a = h[0]
b = h[1] - 5*a
c = h[2] - 10*a - 3*b
assert (a,b,c) == g and h == h[::-1]
x = symbols("x")
p = Poly.from_list(list(reversed(h)), gens=x).sqf_part()
print("independent inversion of minimizer: flat counts", sizes, "H* ascending", h,
      "gamma", (a,b,c), "discriminant", b*b-4*a*c,
      "squarefree degree", p.degree(), "distinct negative roots", p.count_roots(-oo, 0))
```
