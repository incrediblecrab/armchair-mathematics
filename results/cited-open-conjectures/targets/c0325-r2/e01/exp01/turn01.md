```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

V = range(-2, 3)
Z = 1 << 20
pairs = list(product(V, repeat=2))

def bit(n, d=1):
    return 1 << (n // d + 2) if n % d == 0 and -2 <= n // d <= 2 else 0

def offsets(s):
    return tuple(x for x in V if s & bit(x))

def grid_records(own, opposite):
    records = []
    for s, t in product(range(1, 32), repeat=2):
        grid = allowed = touched = 0
        for i, (a, b) in enumerate(pairs):
            if s & bit(a) and t & bit(b):
                grid |= 1 << i
                h, j = own[i]
                touched |= h | (j << 5)
            h, j = opposite[i]
            if bool(s & h) != bool(t & j):
                allowed |= 1 << i
        records.append((s | (t << 5), grid, allowed, touched))
    return records

def master(k, l):
    normals = [(1, 0), (0, 1), (1, 1), (l, k)]
    lines = [(a, b, d * (l if i == 3 else 1))
             for i, (a, b) in enumerate(normals) for d in V]
    # At a vertex sample v + eps*(dx,dy) + eps^2*(ex,ey) on both
    # sides of every incident ray, comparing coefficients lexicographically.
    rays = [(s*b, -s*a, t*a, t*b)
            for a, b in normals for s, t in product((-1, 1), repeat=2)]
    cells, flats = set(), set()
    for (a, b, c), (e, f, g) in combinations(lines, 2):
        w = a*f - b*e
        if not w:
            continue
        x, y = c*f - b*g, a*g - c*e
        if w < 0:
            x, y, w = -x, -y, -w
        val = [A*x + B*y - C*w for A, B, C in lines]
        zero = [i for i, v in enumerate(val) if not v]
        flat = sum(1 << i for i in zero)
        if flat in flats:
            continue
        flats.add(flat)
        pos = sum(1 << i for i, v in enumerate(val) if v > 0)
        for dx, dy, ex, ey in rays:
            m = pos
            for i in zero:
                A, B, _ = lines[i]
                if (A*dx + B*dy, A*ex + B*ey) > (0, 0):
                    m |= 1 << i
            cells.add(m)
    flats.update(Z | (31 << (5*i)) for i in range(4))
    return cells, flats

@lru_cache(None)
def target(u, v):
    return [sum(0 <= j-i-e <= v for i in range(u+1) for e in (0, 1))
            for j in range(u+v+2)]

def join_failure(aff, base, full):
    ds = [m ^ base for m in aff]
    ds = sorted(ds + [m ^ full for m in ds], key=lambda m: (m.bit_count(), m))
    up = [sum(1 << j for j, b in enumerate(ds) if a & b == a) for a in ds]
    for i, a in enumerate(ds):
        for j in range(i+1, len(ds)):
            if a & ds[j] == a:
                continue
            common = up[i] & up[j]
            p = (common & -common).bit_length()-1
            rest = common & ~up[p]
            if rest:
                q = (rest & -rest).bit_length()-1
                return tuple(hex(m) for m in (a, ds[j], ds[p], ds[q]))
    return None

for k, l in [(-1, 1), (2, 1), (3, 2), (3, 1)]:
    red = [(bit(a+b), bit(l*a+k*b, l)) for a, b in pairs]
    blue = [(bit(k*c-l*d, k-l), bit(l*(d-c), k-l)) for c, d in pairs]
    rr, bb = grid_records(red, blue), grid_records(blue, red)
    survivors = []
    for r, rg, ra, rt in rr:
        for b, bg, ba, bt in bb:
            if not (rg & ~ba or bg & ~ra):
                priority = (r & bt == r and b & rt == b)
                survivors.append((priority, r, b))
    cells, flats = master(k, l)
    stats, matches_range = Counter(), []
    closest = candidate = None
    for priority, r, b in sorted(survivors, reverse=True):
        sel = r | (b << 10)
        full = sel | Z
        u, v = r.bit_count(), b.bit_count()
        n = u+v+1
        # Every deletion chamber contains a master chamber; projection of
        # master sign masks and deduplication therefore enumerate it exactly.
        aff = sorted({m & sel for m in cells})
        assert len(aff) == (u+1)*(v+1)
        vertices = {f & full for f in flats if (f & full).bit_count() >= 2}
        modular = any(all(p & q for q in vertices) for p in vertices)
        want = target(u, v)
        matching, wrong = [], []
        for base in aff:
            hist = [0]*(n+1)
            for m in aff:
                d = (m ^ base).bit_count()
                hist[d] += 1
                hist[n-d] += 1
            if hist == want:
                matching.append(base)
            else:
                j = next(j for j in range(n+1) if hist[j] != want[j])
                wrong.append((hex(base), j, hist[j], want[j]))
        failures = []
        for base in matching:
            witness = join_failure(aff, base, full)
            if witness is None:
                break
            failures.append((hex(base), witness))
        both = len(failures) < len(matching)
        obj = tuple(offsets((sel >> (5*i)) & 31) for i in range(4))
        stats.update(dict(nice=1, priority=int(priority), modular=int(modular),
                          base_pairs=len(aff), polynomial_match_pairs=len(matching),
                          no_polynomial_base=int(not matching), no_joint_base=int(not both)))
        matches_range.append(len(matching))
        key = (len(matching), -len(aff), obj)
        if closest is None or key < closest[0]:
            closest = (key, want, [hex(x) for x in matching])
        if not both and (candidate is None or (not matching and candidate[0])):
            candidate = (bool(matching), obj, wrong, failures)
    print("q =", (k, l), "tuples =", 31**4, dict(stats),
          "polynomial-matching antipodal pairs range =",
          (min(matches_range), max(matches_range)) if matches_range else None)
    print("Fewest matches example ((count,-affine cells,(X,Y,C,D)), target, matching bases):", closest)
    if candidate is not None:
        print("COUNTEREXAMPLE (has polynomial match, offsets, coefficient witnesses, join witnesses):", candidate)
    print(flush=True)
```
