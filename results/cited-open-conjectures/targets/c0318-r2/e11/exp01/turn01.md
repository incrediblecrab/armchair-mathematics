```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from pathlib import Path
from tempfile import mkdtemp
import gzip
import hashlib
import random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

out = Path(mkdtemp(prefix="kalai16-", dir=".")).resolve()
print("Artifact directory:", out, flush=True)
N, F, TARGET = 16, 65535, 742900
rng = random.Random(160742900)

def edge(i, j):
    return tuple(sorted((i % N, j % N)))

# Bits 0..15 are indexed by ear tip. All other bits are also genuine chords.
chords = ([edge(i-1, i+1) for i in range(16)] +
          [edge(i, i+d) for d in range(3, 8) for i in range(16)] +
          [edge(i, i+8) for i in range(8)])
bit = {e: 1 << i for i, e in enumerate(chords)}
assert len(bit) == len(chords) == 104
(out / "chords.tsv").write_text("".join(f"{i}\t{a}\t{b}\n"
                                       for i, (a, b) in enumerate(chords)))

# g acts by i -> i+r or i -> r-i. Byte tables transform full chord sets.
lut = []
for g in range(32):
    s, r = (1 if g < 16 else -1), g % 16
    p = [bit[edge(s*a+r, s*b+r)] for a, b in chords]
    rows = []
    for k in range(0, 104, 8):
        row = [0]
        for v in p[k:k+8]:
            row += [h | v for h in row]
        rows.append(row)
    lut.append(rows)

def image(x, g):
    if g == 0:
        return x
    z = 0
    for row in lut[g]:
        z |= row[x & 255]
        x >>= 8
        if not x:
            break
    return z

def inverse(g):
    return (-g) % 16 if g < 16 else g

masks = [m for m in range(1, F+1) if m.bit_count() >= 4
         and not (m & (((m << 1) & F) | (m >> 15)))]
classes = sorted({min(image(m, g) for g in range(32)) for m in masks},
                 key=lambda m: (-m.bit_count(), m))
typ, align = {}, defaultdict(list)
for t, a in enumerate(classes):
    for g in range(32):
        m = image(a, g)
        typ[m] = t
        align[m].append(g)
assert set(typ) == set(masks)

def fillings(a):
    # Delete prescribed tips. Include each subpolygon's base iff it is
    # a chord of the original 16-gon, including the prescribed ears.
    v = [i for i in range(16) if not (a >> i) & 1]
    @cache
    def sub(i, j):
        b = bit.get(edge(v[i], v[j]), 0)
        if j == i+1:
            return (b,)
        return tuple(b | x | y for k in range(i+1, j)
                     for x in sub(i, k) for y in sub(k, j))
    result = sub(0, len(v)-1)
    sub.cache_clear()
    return result

rep, size, pools = [], [], [[] for _ in classes]
for t, a in enumerate(classes):
    seen = set()
    for x in fillings(a):
        if (x & F) != a or x in seen:
            continue
        same = {image(x, g) for g in align[a]}
        seen.update(same)
        pools[t].append(len(rep))
        rep.append(min(same))
        size.append(32 * len(same) // len(align[a]))
assert sum(size) == 2281224 and all(x.bit_count() == 13 for x in rep)
ear_counts = Counter()
for x, s in zip(rep, size):
    ear_counts[(x & F).bit_count()] += s
print("Residual orbits, members, ear histogram:",
      len(rep), sum(size), sorted(ear_counts.items()), flush=True)
with gzip.open(out / "orbits.tsv.gz", "wt") as f:
    for x, s in zip(rep, size):
        f.write(f"{x:x}\t{s}\n")

# Enumerate all feasible ear-type patterns. For quadrules the fourth
# mask is forced. Retain several oriented templates per pattern.
@cache
def eligible(u):
    v, ans = u, []
    while v:
        if v in typ:
            ans.append(v)
        v = (v-1) & u
    return ans

key = {m: (typ[m], m) for m in masks}
templates = defaultdict(list)
def add(ms):
    k = tuple(typ[m] for m in ms)
    if len(templates[k]) < 96:
        templates[k].append(ms)

for a in classes:
    add((a,))
    for b in eligible(F ^ a):
        if key[b] < key[a]:
            continue
        add((a, b))
        rem = F ^ a ^ b
        for c in eligible(rem):
            if key[c] < key[b]:
                continue
            add((a, b, c))
            d = rem ^ c
            if d in typ and key[c] <= key[d]:
                add((a, b, c, d))

patterns = sorted(templates)
ri, ci = [], []
for j, k in enumerate(patterns):
    ri.extend(k)
    ci.extend([j] * len(k))
A = coo_matrix((np.ones(len(ri)), (ri, ci)),
               shape=(len(classes), len(patterns))).tocsc()
demand = np.array([len(p) for p in pools])
mass = [sum(size[i] for i in p) for p in pools]
plan = linprog(np.ones(len(patterns)), A_eq=A, b_eq=demand, method="highs")
assert plan.success, plan.message

# Exact dual lower bound: check every mask pattern, not just LP support.
y = [max(Fraction(0), Fraction(float(v)).limit_denominator(4096))
     for v in plan.eqlin.marginals]
scale = max(Fraction(1), max(sum(y[t] for t in k) for k in patterns))
lb = sum(v*s for v, s in zip(y, mass)) / scale
print("Ear types, pattern counts, exact mask-dual lower bound:",
      len(classes), dict(sorted(Counter(map(len, patterns)).items())), lb,
      flush=True)
with (out / "ear-dual.tsv").open("w") as f:
    for a, v in zip(classes, y):
        f.write(f"{a:04x}\t{v/scale}\n")

# The LP only schedules attempts. An actual bin is accepted only after
# full 104-bit disjointness checks. High-ear patterns have first access
# to their LP allocation of four-ear partners.
def try_bin(k):
    ms = rng.choice(templates[k])
    taken, oriented, union = [], [], 0
    for m in ms:
        t = typ[m]
        p = pools[t]
        if len(p) <= sum(u == t for u, _ in taken):
            return None
        for attempt in range(14):
            j = rng.randrange(len(p))
            if (t, j) in taken:
                continue
            i = p[j]
            gs = align[m]
            start = rng.randrange(len(gs))
            for h in range(len(gs)):
                z = image(rep[i], gs[(start+h) % len(gs)])
                if not (z & union):
                    break
            else:
                continue
            break
        else:
            return None
        oriented.append((i, z))
        union |= z
        taken.append((t, j))
    for t, j in sorted(taken, reverse=True):
        p = pools[t]
        p[j] = p[-1]
        p.pop()
    return oriented

bins = []
jobs = [(k, int(np.floor(v + 1e-7))) for k, v in zip(patterns, plan.x)
        if v >= 1-1e-7]
jobs.sort(key=lambda kv: (-max(classes[t].bit_count() for t in kv[0]),
                          -len(kv[0]), kv[1], kv[0]))
for k, n in jobs:
    done = fails = 0
    while done < n and fails < 30:
        group = try_bin(k)
        if group is None:
            fails += 1
        else:
            bins.append((Fraction(max(size[i] for i, _ in group)),
                         tuple(z for _, z in group)))
            done += 1
            fails = 0
print("Joint allocations by bin size:", dict(sorted(Counter(
      len(b) for _, b in bins).items())), "unallocated orbits:",
      sum(map(len, pools)), flush=True)

# Cover leftovers exactly using the best single-orbit bin. Transitivity
# lets us fix the first member, and no residual bin has more than 4 members.
def self_bin(x):
    partners = sorted({z for g in range(32) if not (x & (z := image(x, g)))})
    best = (x, partners[0]) if partners else (x,)
    cap = 16 // (x & F).bit_count()
    if cap <= 2:
        return best
    for j, b in enumerate(partners):
        for h in range(j+1, len(partners)):
            c = partners[h]
            if b & c:
                continue
            best = (x, b, c)
            if cap == 3:
                return best
            for d in partners[h+1:]:
                if not ((b | c) & d):
                    return (x, b, c, d)
    return best

for p in pools:
    for i in p:
        b = self_bin(rep[i])
        bins.append((Fraction(size[i], len(b)), b))

cert = out / "bins.tsv.gz"
with gzip.open(cert, "wt") as f:
    for w, b in bins:
        f.write(f"{w}\t" + "\t".join(f"{z:x}" for z in b) + "\n")

# Independently replay the saved certificate; in particular, count
# repeated representatives of one orbit with their full multiplicity.
expected = dict(zip(rep, size))
covered, hist = defaultdict(Fraction), Counter()
cost = Fraction(0)
digest = hashlib.sha256()
with gzip.open(cert, "rb") as f:
    for line in f:
        digest.update(line)
        ws, *zs = line.decode("ascii").split()
        w = Fraction(ws)
        assert w > 0 and 1 <= len(zs) <= 4
        union = 0
        for zs0 in zs:
            z = int(zs0, 16)
            assert z.bit_count() == 13 and not (union & z)
            union |= z
            r = min(image(z, inverse(g)) for g in align[z & F])
            assert r in expected
            covered[r] += w
        cost += w
        hist[len(zs)] += 1
assert covered.keys() == expected.keys()
assert all(covered[x] >= s for x, s in expected.items())
print("Verified bins by size:", sorted(hist.items()))
print("Exact cost:", cost, "target minus cost:", TARGET-cost)
print("Residual hypothesis certified:", cost <= TARGET)
print("SHA256 of decompressed bins.tsv:", digest.hexdigest())
```
