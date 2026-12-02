```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd, comb, prod

I = range(4)
E = [tuple(int(i == j) for j in I) for i in I]
N = E + [tuple(E[i][k] + s*E[j][k] for k in I)
         for i, j in combinations(I, 2) for s in (-1, 1)]
N += [(1,) + t for t in product((-1, 1), repeat=3)]
ALL = (1 << 24) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def primitive(v):
    g = gcd(*v)
    if not g:
        return None
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def cross3(x, y, z):
    out = []
    for h in I:
        a, b, c = [j for j in I if j != h]
        d = (x[a]*(y[b]*z[c]-y[c]*z[b])
             - x[b]*(y[a]*z[c]-y[c]*z[a])
             + x[c]*(y[a]*z[b]-y[b]*z[a]))
        out.append((-1)**h*d)
    return tuple(out)

def linear_product(roots):
    p = [1]
    for r in roots:
        p = [x-r*y for x, y in zip(p+[0], [0]+p)]
    return tuple(p)

def target(roots):
    p = [1]
    for r in roots:
        q = [0]*(len(p)+r)
        for i, v in enumerate(p):
            for j in range(r+1):
                q[i+j] += v
        p = q
    return tuple(p)

# Exact parent flats: proportional exterior products identify equal spans.
lines, hypers = defaultdict(int), defaultdict(int)
pairs = list(combinations(I, 2))
for i, j in combinations(range(24), 2):
    x, y = N[i], N[j]
    w = primitive(tuple(x[a]*y[b]-x[b]*y[a] for a, b in pairs))
    lines[w] |= (1 << i) | (1 << j)
for i, j, k in combinations(range(24), 3):
    w = primitive(cross3(N[i], N[j], N[k]))
    if w is not None:
        hypers[w] |= (1 << i) | (1 << j) | (1 << k)
L = tuple(lines.values())
F = tuple(hypers.values())
line_of = {p: l for l in L for p in combinations(bits(l), 2)}
assert len(line_of) == comb(24, 2) and max(h.bit_count() for h in F) < 18
inc = {h: [l for l in L if not l & ~h] for h in F}

def flats_chi(A):
    l2 = [l & A for l in L if (l & A).bit_count() >= 2]
    mu2 = {l: max(0, (l & A).bit_count()-1) for l in L}
    l3, c3 = [], 0
    for h in F:
        f = h & A
        if f.bit_count() < 3:
            continue
        i, j, *_ = bits(f)
        if not f & ~line_of[i, j]:
            continue
        l3.append(f)
        c3 -= 1 - f.bit_count() + sum(mu2[l] for l in inc[h])
    p = (1, -A.bit_count(), sum(mu2.values()), c3)
    return l2, l3, p + (-sum(p),)

# Generate W(F4) by signed permutations and reflection in (1,1,1,1).
Gens = [E[0]] + [tuple(E[i][k]-E[i+1][k] for k in I)
                   for i in range(3)] + [(1, 1, 1, 1)]
def refl_num(v, a):
    d, q = dot(a, a), 2*dot(v, a)
    return tuple(d*x-q*y for x, y in zip(v, a))

gens = [tuple(N.index(primitive(refl_num(v, a))) for v in N) for a in Gens]
identity = tuple(range(24))
W, todo = {identity}, [identity]
while todo:
    p = todo.pop()
    for g in gens:
        q = tuple(g[i] for i in p)
        if q not in W:
            W.add(q)
            todo.append(q)
assert len(W) == 576  # -identity acts trivially on planes
WB = [tuple(1 << i for i in p) for p in W]

def chamber_mask(x):
    vals = [dot(x, v) for v in N]
    assert all(vals)
    return sum(1 << i for i, v in enumerate(vals) if v < 0)

x0 = (1, 3, 9, 27)
orbit, todo = {x0}, [x0]
while todo:
    x = todo.pop()
    for a in Gens:
        d = dot(a, a)
        y = refl_num(x, a)
        assert all(t % d == 0 for t in y)
        y = tuple(t//d for t in y)
        if y not in orbit:
            orbit.add(y)
            todo.append(y)
chambers = {chamber_mask(x) for x in orbit}
assert len(chambers) == len(orbit) == 1152

def bad_join(regions, base):
    s = sorted((x ^ base for x in regions), key=lambda m: (m.bit_count(), m))
    contains = [sum(1 << j for j, x in enumerate(s) if (x >> i) & 1)
                for i in range(24)]
    up = []
    for x in s:
        u = (1 << len(s))-1
        for i in bits(x):
            u &= contains[i]
        up.append(u)
    for i, u in enumerate(up):
        for j in range(i+1, len(s)):
            c = u & up[j]
            k = (c & -c).bit_length()-1
            rest = c & ~up[k]
            if rest:
                h = (rest & -rest).bit_length()-1
                return s[i], s[j], s[k], s[h]
    return None

base = chamber_mask(x0)
control = (1, 5, 7, 11)
hist = Counter((base ^ r).bit_count() for r in chambers)
assert flats_chi(ALL)[2] == linear_product(control)
assert tuple(hist[i] for i in range(25)) == target(control)
assert bad_join(chambers, base) is None
print("Parent control: 1152 chambers; correct product and all",
      comb(1152, 2), "distinct unordered pairs have joins.", flush=True)

def find_partition(A, l2, l3, sizes):
    # For each line of size t, a single block meets it in 0, 1, or t-1.
    adj = [A & ~(1 << i) for i in range(24)]
    long_lines = []
    for l in l2:
        t = l.bit_count()
        if t == 2:
            i, j = bits(l)
            adj[i] &= ~(1 << j)
            adj[j] &= ~(1 << i)
        else:
            long_lines.append((l, t-1))
    def blocks(p, k, chosen=0):
        if not k:
            if all((l & chosen).bit_count() in (0, 1, mx) for l, mx in long_lines):
                yield chosen
            return
        while p.bit_count() >= k:
            b = p & -p
            p ^= b
            yield from blocks(p & adj[b.bit_length()-1], k-1, chosen | b)
    largest = list(blocks(A, sizes[3]))
    if not largest:
        return False, None
    middle = largest if sizes[2] == sizes[3] else list(blocks(A, sizes[2]))
    flats = [(l, 2) for l in l2] + [(h, 3) for h in l3] + [(A, 4)]
    for c in largest:
        for b in middle:
            if b & c or (sizes[2] == sizes[3] and b >= c):
                continue
            rem = A ^ (b | c)
            for i in bits(rem):
                p = (1 << i, rem ^ (1 << i), b, c)
                for f, rank in flats:
                    counts = [(f & block).bit_count() for block in p]
                    if 1 not in counts or sum(v != 0 for v in counts) != rank:
                        break
                else:
                    # Independent verification from the definitions.
                    assert tuple(v.bit_count() for v in p) == sizes
                    dets = Counter(abs(dot(cross3(N[i], N[j], N[k]), N[h]))
                                   for i,j,k,h in product(*(bits(v) for v in p)))
                    assert 0 not in dets and sum(dets.values()) == prod(sizes)
                    assert all(any((f & v).bit_count() == 1 for v in p)
                               for f in [1 << i for i in bits(A)] + l2 + l3 + [A])
                    return True, (tuple(tuple(bits(v)) for v in p), dict(dets))
    return True, None

for k in (3, 4, 5, 6):
    n = 24-k
    root_table = {}
    for a in range(1, n):
        for b in range(a, n):
            c = n-1-a-b
            if c < b:
                break
            sizes = (1, a, b, c)
            root_table[linear_product(sizes)] = sizes
    seen = set()
    counts, weighted = Counter(), Counter()
    for D in combinations(range(24), k):
        d = sum(1 << i for i in D)
        if d in seen:
            continue
        images = {sum(p[i] for i in D) for p in WB}
        seen.update(images)
        counts["all"] += 1
        weighted["all"] += len(images)
        A = ALL ^ d
        l2, l3, chi = flats_chi(A)
        if chi not in root_table:
            continue
        counts["split"] += 1
        weighted["split"] += len(images)
        sizes = root_table[chi]
        has_big, part = find_partition(A, l2, l3, sizes)
        if has_big:
            counts["possible_largest_block"] += 1
            weighted["possible_largest_block"] += len(images)
        if part is not None:
            counts["nice"] += 1
            weighted["nice"] += len(images)
            print("NICE", D, "orbit", len(images), "sizes", sizes, "flats",
                  (n, len(l2), len(l3), 1), "partition and |det| counts", part, flush=True)
    assert len(seen) == weighted["all"] == comb(24, k)
    keys = ("all", "split", "possible_largest_block", "nice")
    print("deleted", k, keys, "orbits", tuple(counts[s] for s in keys),
          "labelled", tuple(weighted[s] for s in keys), flush=True)
```
