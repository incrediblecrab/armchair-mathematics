```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import sympy as sp

# Polynomial-basis labels in F_2[t]/(t^4+t+1); 16 denotes infinity.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 16:
            x ^= 19
        y >>= 1
    return z

def power(x, n):
    y = 1
    for _ in range(n):
        y = mul(y, x)
    return y

def perm(f):
    return tuple(f(x) for x in range(17))

def image(h, g):
    return sum(1 << g[x] for x in range(17) if h >> x & 1)

def orbit(start, step):
    seen = {start}
    todo = [start]
    while todo:
        for v in step(todo.pop()):
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen

tr = perm(lambda x: x ^ 1 if x < 16 else 16)
sc = lambda u: perm(lambda x: mul(u, x) if x < 16 else 16)
inv = perm(lambda x: 16 if x == 0 else 0 if x == 16 else power(x, 14))
sq = perm(lambda x: mul(x, x) if x < 16 else 16)
T = (1 << 16) | sum(1 << x for x in range(16) if power(x, 4) == x)
H = sorted(orbit(T, lambda h: (image(h, g) for g in (tr, sc(2), inv))))
assert len(H) == 68 and all(h.bit_count() == 5 for h in H)
assert len({s for h in H for s in combinations([x for x in range(17) if h >> x & 1], 3)}) == 680
fibers = {}
for h in H:
    l = T & h
    if l.bit_count() == 2:
        fibers.setdefault(l, []).append(h)
assert sorted(map(len, fibers.values())) == [4] * 10

@lru_cache(None)
def vertices(types):
    # Enumerate basic feasible solutions of A w = (3,3,3,3,3), w >= 0.
    if not types:
        return ()
    A = sp.Matrix([[t >> i & 1 for t in types] for i in range(5)])
    b = sp.ones(5, 1) * 3
    rows = list(A.T.rref()[1])
    if A.row_join(b).rank() != len(rows):
        return ()
    out = set()
    for cols in combinations(range(len(types)), len(rows)):
        S = A.extract(rows, cols)
        if S.det() == 0:
            continue
        w = S.inv() * b.extract(rows, [0])
        if min(w) < 0:
            continue
        v = [0] * len(types)
        for j, u in zip(cols, w):
            v[j] = u
        assert A * sp.Matrix(v) == b and sum(v) == 5
        out.add(tuple(v))
    return tuple(sorted(out))

counts = Counter()
survive = set()
for ls in combinations(sorted(fibers), 4):
    for hs in product(*(fibers[l] for l in ls)):
        counts["tested"] += 1
        hs = tuple(sorted(hs))
        ff = (T,) + hs
        meets = [a & b for a, b in combinations(ff, 2)]
        if any(m.bit_count() != 2 for m in meets):
            continue
        counts["pairwise_secant"] += 1
        if len(set(meets)) != 10:
            continue
        counts["no_triply_shared_line"] += 1
        inc = [sum((h >> x & 1) << i for i, h in enumerate(ff)) for x in range(17)]
        if max(map(int.bit_count, inc)) > 3:
            continue
        counts["point_multiplicity_at_most_three"] += 1
        types = tuple(sorted(t for t in inc if t.bit_count() == 3))
        assert len(types) == len(set(types))
        if vertices(types):
            counts["exact_empty_heavy_packing"] += 1
            survive.add(hs)

omega = next(x for x in range(2, 16) if T >> x & 1)
gens = (tr, sc(omega), inv, sq)
assert all(image(T, g) == T for g in gens)
maps = [{h: image(h, g) for h in H} for g in gens]
remaining = survive.copy()
reps = []
while remaining:
    rep = min(remaining)
    orb = orbit(rep, lambda hs: (tuple(sorted(m[h] for h in hs)) for m in maps))
    assert orb <= remaining
    remaining -= orb
    reps.append((rep, len(orb)))

print("T =", T, "successive counts =", dict(counts))
print("semilinear T-stabilizer orbit sizes =", dict(Counter(n for _, n in reps)))
for rep, n in reps:
    ff = (T,) + rep
    inc = [sum((h >> x & 1) << i for i, h in enumerate(ff)) for x in range(17)]
    pts = sorted((t, x) for x, t in enumerate(inc) if t.bit_count() == 3)
    vs = vertices(tuple(t for t, x in pts))
    print("heavy masks", ff, "orbit", n, "triple points", [x for t, x in pts],
          "mass vertices", vs)
```
