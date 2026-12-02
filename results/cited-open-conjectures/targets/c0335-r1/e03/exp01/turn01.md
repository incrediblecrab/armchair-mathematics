```python
from collections import Counter
from fractions import Fraction
from functools import cache

N, CAP, CUT = 60, 30, 6971

def partitions(total, slots, least=1):
    if total == 0:
        yield ()
    elif slots and total <= slots * CAP:
        for t in range(max(least, total - (slots - 1) * CAP), min(CAP, total) + 1):
            for tail in partitions(total - t, slots - 1, t):
                yield (t,) + tail

def edge(t):
    return t * (N - t)

# F excludes the incoming edge. Each option records its cheapest realization.
F, options = {1: 0}, {}
for s in [*range(2, 31), N]:
    options[s] = sorted(
        (sum(edge(t) + F[t] for t in p), p)
        for p in partitions(s - 1, 6 if s == N else 5)
    )
    F[s] = options[s][0][0]

# A rooted tree's code is the sorted tuple of its children's codes.
# For equal child sizes, take nondecreasing indices in the same catalogue.
def assemble(p, slack):
    menus = [catalogue(t, slack) for t in p]
    chosen = []
    def visit(i, left, start):
        if i == len(p):
            yield slack - left, tuple(sorted(chosen))
            return
        for j in range(start, len(menus[i])):
            extra, tree = menus[i][j]
            if extra > left:
                break
            chosen.append(tree)
            same = i + 1 < len(p) and p[i + 1] == p[i]
            yield from visit(i + 1, left - extra, j if same else 0)
            chosen.pop()
    yield from visit(0, slack, 0)

@cache
def catalogue(s, slack):
    if s == 1:
        return ((0, ()),)
    out = []
    for base, p in options[s]:
        rem = F[s] + slack - base
        if rem < 0:
            break
        for used, tree in assemble(p, rem):
            out.append((base - F[s] + used, tree))
    return tuple(sorted(out))

@cache
def size(t):
    return 1 + sum(map(size, t))

def centroid_key(tree):
    for i, t in enumerate(tree):
        if size(t) == CAP:
            other = tree[:i] + tree[i+1:]
            return 2, tuple(sorted((t, other)))
    return 1, tree

def parents(tree):
    p = []
    def visit(t, parent):
        v = len(p)
        p.append(parent)
        for child in t:
            visit(child, v)
    visit(tree, -1)
    return p

def dx(p, x):
    sub = x.copy()
    for i in range(N - 1, 0, -1):
        sub[p[i]] += sub[i]
    y = [sum(sub[1:])] + [0] * (N - 1)
    for i in range(1, N):
        y[i] = y[p[i]] + sub[0] - 2 * sub[i]
    return y

def bounds(x, y):
    ratios = [Fraction(b, a) for a, b in zip(x, y)]
    return min(ratios), max(ratios)

def diameter(p):
    heights = [0] * N
    d = 0
    for i in range(N - 1, 0, -1):
        v, h = p[i], heights[i] + 1
        d = max(d, heights[v] + h)
        heights[v] = max(heights[v], h)
    return d

def profile_tree(deficient_side):
    star = lambda k: ((),) * k
    side = tuple(sorted(star(k) for k in deficient_side))
    return tuple(sorted([star(5)] * 5 + [side]))

C = centroid_key(profile_tree((3, 5, 5, 5, 5)))
R = centroid_key(profile_tree((4, 4, 5, 5, 5)))
records, rooted_keys = {}, set()
rooted_count = Counter()
for base, p in options[N]:
    if base > CUT:
        break
    for extra, tree in assemble(p, CUT - base):
        assert tree not in rooted_keys
        rooted_keys.add(tree)
        pa = parents(tree)
        assert len(pa) == N
        degrees = [0] + [1] * (N - 1)
        for v in pa[1:]:
            degrees[v] += 1
        if max(degrees) != 6:
            continue
        key = centroid_key(tree)
        rooted_count[key[0]] += 1
        w = base + extra
        if key in records:
            assert records[key][0] == w
            continue
        x = [1] * N
        for k in range(49):
            y = dx(pa, x)
            if k == 0:
                assert sum(y) == 2 * w
            if k == 8:
                short = bounds(x, y)
            if k == 48:
                tight = bounds(x, y)
            x = y
        records[key] = (w, diameter(pa), short, tight, pa)

scale = 10**12
def enclosure(pair):
    lo, hi = pair
    return (lo * scale).__floor__(), (hi * scale).__ceil__()

c, r = records[C], records[R]
others = [rec for key, rec in records.items() if key not in (C, R)]
print("Root minimum W:", F[N], "qualifying root size partitions:",
      sum(base <= CUT for base, _ in options[N]))
print("Rooted count before exact-degree filter:", len(rooted_keys))
print("Centroid multiplicity type (1 or 2), rooted then deduplicated:",
      sorted(rooted_count.items()), sorted(Counter(key[0] for key in records).items()))
print("Survivors by diameter:", sorted(Counter(z[1] for z in records.values()).items()))
print("Total exact-degree unrooted survivors:", len(records))
for label, z in (("C", c), ("R", r)):
    print(label, "W, diameter:", z[:2], "bounds at k=8:", *z[2],
          "k=48 outward endpoints / 10^12:", enclosure(z[3]))
print("R-C gap, outward endpoints / 10^12:",
      enclosure((r[3][0] - c[3][1], r[3][1] - c[3][0])))
print("High-W lower bound:", Fraction(CUT + 1, 30),
      "strictly exceeds U48(R):", Fraction(CUT + 1, 30) > r[3][1])

if others:
    print("Minimum L8 over survivors other than C,R:", min(z[2][0] for z in others))
    print("Minimum L48 over those survivors, rounded down / 10^12:",
          (scale * min(z[3][0] for z in others)).__floor__())
    for name, ref in (("C", c), ("R", r)):
        below = [z for z in others if z[3][1] < ref[3][0]]
        overlap = [z for z in others if not (z[3][1] < ref[3][0] or ref[3][1] < z[3][0])]
        print(name, "others certified below / overlapping / certified above:",
              len(below), len(overlap), len(others) - len(below) - len(overlap))
        if below or overlap:
            z = min(below or overlap, key=lambda a: a[3][1])
            print("Witness parent array (vertex 0 root):", z[4],
                  "W:", z[0], "outward endpoints / 10^12:", enclosure(z[3]))
```
