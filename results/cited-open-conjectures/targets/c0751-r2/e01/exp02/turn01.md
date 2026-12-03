```python
from itertools import combinations, product, count
from collections import defaultdict, Counter
from fractions import Fraction
from math import gcd, lcm

def primitive(v):
    g = gcd(*v)
    if not g:
        raise ValueError("zero projective representative")
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def cross(a, b):
    x, y, z = a
    X, Y, Z = b
    return (y*Z-z*Y, z*X-x*Z, x*Y-y*X)

ix = range(4)
pairs = list(combinations(ix, 2))
triples = list(combinations(ix, 3))
E = [tuple(int(i == j) for j in ix) for i in ix]
U = E + [tuple(E[i][k] + s*E[j][k] for k in ix)
         for i, j in pairs for s in (1, -1)]
U += [(1,) + x for x in product((1, -1), repeat=3)]
assert len(set(U)) == 24

def line(a, b):
    return primitive(tuple(a[i]*b[j] - a[j]*b[i] for i, j in pairs))

def minors(a, b, c):
    return tuple(a[i]*(b[j]*c[k]-b[k]*c[j])
                 - a[j]*(b[i]*c[k]-b[k]*c[i])
                 + a[k]*(b[i]*c[j]-b[j]*c[i]) for i, j, k in triples)

supports = defaultdict(int)
representatives = {}
for i, j in combinations(range(24), 2):
    key = line(U[i], U[j])
    supports[key] |= (1 << i) | (1 << j)
    representatives[key] = (U[i], U[j])
keys = list(supports)
line_masks = [supports[k] for k in keys]
reps = [representatives[k] for k in keys]

A = E[0]
B = [tuple(E[i][k]+E[j][k] for k in ix)
     for i, j in ((1, 2), (1, 3), (2, 3))]
fixed = [keys.index(line(A, b)) for b in B]
assert all(line_masks[j].bit_count() == 2 for j in fixed)
protected = {0, *(U.index(b) for b in B)}
free = sorted(set(range(24)) - protected)
masks = [()] + list(combinations(free, 2))
ret = [(2**24-1) ^ sum(1 << i for i in m) for m in masks]
sizes = [[(s & r).bit_count() for s in line_masks] for r in ret]

# The nonendpoint infinity points on each fixed line are r*A + b.
options = []
for b in B:
    rs = set()
    for v, w in reps:
        a1, b1 = minors(A, v, w), minors(b, v, w)
        if not any(a1):
            continue  # meets at A, or is the fixed line itself
        k = next(i for i, x in enumerate(a1) if x)
        r = Fraction(-b1[k], a1[k])
        if r and all(r*x+y == 0 for x, y in zip(a1, b1)):
            rs.add(r)
    options.append(sorted(rs))
print("protected", sorted(protected), "free order", free)
print("secants by cardinality", sorted(Counter(s.bit_count() for s in line_masks).items()))
print("r options", [[str(r) for r in rs] for rs in options])

labels = ("finite", "three_companion", "three_even_companion", "three_parity",
          "all_ordinary_companion", "all_ordinary_parity", "all_line_parity", "all_plane_parity")
results = [[0]*len(labels) for _ in masks]
seen = set()
sample_rank = sample = None
odd_group_hist = Counter()
plane_cases = []

def affine_points(hp, keep):
    scale = lcm(*(abs(d) for i, d in enumerate(hp) if keep >> i & 1))
    return [tuple(x*(scale // d) for x in p[1:])
            for i, (p, d) in enumerate(zip(U, hp)) if keep >> i & 1], scale

for r, s, t in product(*options):
    hq = (Fraction(2), -r-s+t, -r+s-t, r-s-t)
    den = lcm(*(x.denominator for x in hq))
    h = primitive(tuple(int(x*den) for x in hq))
    assert h not in seen
    seen.add(h)
    hp = [dot(h, p) for p in U]
    infinity = sum(1 << i for i, d in enumerate(hp) if not d)
    valid = [mi for mi, keep in enumerate(ret) if not (infinity & keep)]
    if not valid:
        continue
    groups = defaultdict(list)
    fixed_dirs = {}
    for j, (v, w) in enumerate(reps):
        dv, dw = dot(h, v), dot(h, w)
        if not (dv or dw):
            continue  # whole line at infinity: no retained points
        d = primitive(tuple(dv*y-dw*x for x, y in zip(v[1:], w[1:])))
        groups[d].append(j)
        if j in fixed:
            fixed_dirs[j] = d
    assert len(set(fixed_dirs.values())) == 3
    for mi in valid:
        ks = sizes[mi]
        ns = 24-len(masks[mi])
        row = results[mi]
        row[0] += 1
        three = [[ks[j] for j in groups[fixed_dirs[f]] if ks[j] >= 2] for f in fixed]
        companion = all(len(g) >= 2 for g in three)
        even_companion = all(sum(k % 2 == 0 for k in g) >= 2 for g in three)
        parity = all(sum(k-1 for k in g) % 2 == 0 for g in three)
        row[1] += companion
        row[2] += even_companion
        row[3] += parity
        if not companion:
            continue
        active = {d: [ks[j] for j in js if ks[j] >= 2] for d, js in groups.items()}
        active = {d: g for d, g in active.items() if g}
        levels = {d: ns - sum(k-1 for k in g) for d, g in active.items()}
        ordinary = [d for d, g in active.items() if 2 in g]
        row[4] += all(len(active[d]) >= 2 for d in ordinary)
        row[5] += all(levels[d] % 2 == 0 for d in ordinary)
        odd = [d for d, n in levels.items() if n % 2]
        if parity:
            odd_group_hist[len(odd)] += 1
        if odd:
            rank = (not parity, len(masks[mi]), max(map(abs,h)), sum(map(abs,h)), masks[mi], h)
            if sample_rank is None or rank < sample_rank:
                sample_rank = rank
                P, scale = affine_points(hp, ret[mi])
                d = min(odd)
                a = next(cross(d, e) for e in ((1,0,0),(0,1,0),(0,0,1)) if any(cross(d, e)))
                b = cross(d, a)
                for k in count():
                    u = primitive(tuple(x+k*y for x, y in zip(a, b)))
                    vals = sorted({dot(p, u) for p in P})
                    if len(vals) == levels[d]:
                        break
                sample = dict(deleted=masks[mi], h=h, passed_three_parity=parity,
                              secant_direction=d, u=u, scale=scale,
                              scaled_dot_values=vals, m=len(vals))
            continue
        row[6] += 1
        P, scale = affine_points(hp, ret[mi])
        normals = {primitive(cross(d, e)) for d, e in combinations(active, 2)}
        table = Counter(len({dot(p, u) for p in P}) for u in normals)
        ok = not any(n % 2 for n in table)
        row[7] += ok
        plane_cases.append((masks[mi], h, ns, sorted(Counter(levels.values()).items()),
                            sorted(table.items()), ok))

print("distinct triples/planes", len(seen))
print("columns", labels)
print("no deletions", results[0])
print("sum over two-deletion masks", tuple(map(sum, zip(*results[1:]))))
print("per-mask counts: entries are codes for the following exact count tuples")
codes = sorted(set(tuple(row) for row in results[1:]))
for i, c in enumerate(codes):
    print(i, c)
lookup = {m: codes.index(tuple(row)) for m, row in zip(masks[1:], results[1:])}
for i, a in enumerate(free[:-1]):
    print(a, ":", *(lookup[a, b] for b in free[i+1:]))
print("number of odd secant directions per three-parity survivor, frequencies:",
      sorted(odd_group_hist.items()))
print("direct dot-product witness for one chart:", sample)
print("line-all-even cases (mask,h,generic count,single table,cross table,all-even):", plane_cases)
```
