```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Extended binary Golay code, coordinates F_23 union {infinity}.
n, inf = 24, 23
full = (1 << n) - 1
poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
code = [0]
for j in range(12):
    v = poly << j
    v |= (v.bit_count() & 1) << inf
    code += [w ^ v for w in code]
octads = {w for w in code if w.bit_count() == 8}
dodecads = {w for w in code if w.bit_count() == 12}
assert len(octads) == 759 and len(dodecads) == 2576

def mask(points):
    return sum(1 << int(x) for x in points)

def mapmask(p, w):
    z = 0
    while w:
        b = w & -w
        z |= 1 << int(p[b.bit_length()-1])
        w ^= b
    return z

trans = [(i+1) % 23 for i in range(23)] + [inf]
invmap = [inf] + [(-pow(i, -1, 23)) % 23 for i in range(1, 23)] + [0]
O = min(octads)
outside = [i for i in range(24) if not (O >> i) & 1]
def signatures(x):
    return {tuple(sorted(w & O for w in octads
                         if (w >> x) & (w >> y) & 1 and (w & O).bit_count() == 4)): y
            for y in outside if y != x}
x, y = outside[:2]
sx, sy = signatures(x), signatures(y)
assert len(sx) == 15 and sx.keys() == sy.keys()
extra = list(range(n))
extra[x] = y
for key, u in sx.items():
    extra[u] = sy[key]
for p in (trans, invmap, extra):
    assert {mapmask(p, w) for w in octads} == octads
M24 = PermutationGroup([Permutation(p) for p in (trans, invmap, extra)])
assert M24.order() == 244823040
M23 = M24.stabilizer(inf)
assert M23.order() == 10200960

I = np.arange(n, dtype=np.uint8)
def transversals(G, preferred=()):
    base, sg = G.schreier_sims_incremental(base=list(preferred))
    ss = [np.array(s.array_form, dtype=np.uint8) for s in sg]
    levels = []
    for b in base:
        orb, known = [I], {b}
        for t in orb:
            for s in ss:
                a = int(s[t[b]])
                if a not in known:
                    known.add(a)
                    orb.append(s[t])
        if len(orb) > 1:
            levels.append((b, np.stack(orb)))
        ss = [s for s in ss if s[b] == b]
    assert prod(len(t) for _, t in levels) == G.order()
    return levels

def cycles(p):
    seen, ans = set(), []
    for i in range(n):
        if i not in seen:
            C = []
            while i not in seen:
                seen.add(i)
                C.append(i)
                i = int(p[i])
            ans.append(C)
    return sorted(ans, key=lambda a: -len(a))

def shape(p):
    return tuple(map(len, cycles(p)))

def normalizer(G, g):
    cs = cycles(g)
    d = lcm(*map(len, cs))
    if d == 1:
        return int(G.order())
    # Choose the base along cycles so that once the first image is
    # chosen, subsequent images on that cycle are forced for each k.
    preferred = [a for C in cs for a in C][:9]
    chain = transversals(G, preferred)
    lengths = np.zeros(n, dtype=np.uint8)
    for C in cs:
        lengths[C] = len(C)
    gi = np.argsort(g)
    power = I
    total = 0
    for k in range(1, d):
        power = g[power]
        if gcd(k, d) != 1:
            continue
        A = I.reshape(1, n)
        fixed = set()
        for b, ts in chain:
            blocks = []
            for begin in range(0, len(A), max(1, 150000 // len(ts))):
                Z = A[begin:begin+max(1, 150000 // len(ts))][:, ts].reshape(-1, n)
                ok = lengths[Z[:, b]] == lengths[b]
                if g[b] == b or int(g[b]) in fixed:
                    ok &= Z[:, g[b]] == power[Z[:, b]]
                if int(gi[b]) in fixed:
                    ok &= Z[:, b] == power[Z[:, gi[b]]]
                if np.any(ok):
                    blocks.append(Z[ok])
            fixed.add(b)
            if not blocks:
                A = np.empty((0, n), dtype=np.uint8)
                break
            A = np.concatenate(blocks)
        total += int(np.count_nonzero(np.all(A[:, g] == power[A], axis=1)))
    assert total % d == 0
    return total

def cyclic_columns(G):
    N = int(G.order())
    chain = transversals(G)
    rng = np.random.default_rng(224)
    S = np.tile(I, (4096, 1))
    for _, ts in chain:
        S = np.take_along_axis(S, ts[rng.integers(len(ts), size=len(S))], axis=1)
    reps = {shape(I): I}
    for p in S:
        reps.setdefault(shape(p), p)
    for p in list(reps.values()):
        a = p
        while not np.array_equal(a, I):
            reps.setdefault(shape(a), a)
            a = p[a]
    weights = {}
    for typ, g in reps.items():
        d = lcm(*typ)
        normal = normalizer(G, g)
        assert normal and N % normal == 0 and normal % d == 0
        weights[typ] = (N // normal) * sum(gcd(k, d) == 1 for k in range(d))
    # Sampling only supplies witnesses. Distinct shapes cannot be conjugate
    # cyclic classes, and this equality proves that no class was missed.
    print("order", N, "cyclic columns", len(weights), "total", sum(weights.values()),
          "deficit", N-sum(weights.values()), flush=True)
    assert sum(weights.values()) == N
    return reps, weights

points = range(24)
sextets = set()
for T in combinations(points, 4):
    a = mask(T)
    sext = tuple(sorted([a] + [w ^ a for w in octads if w & a == a]))
    assert len(sext) == 6 and sum(sext) == full
    sextets.add(sext)
trios = {tuple(sorted((v, w, full ^ v ^ w))) for v in octads for w in octads
         if v < w and not (v & w)}
pairs12 = {tuple(sorted((w, full ^ w))) for w in dodecads}
assert (len(sextets), len(trios), len(pairs12)) == (1771, 3795, 1288)
assert all(all(w in octads for w in t) for t in trios)

def singles(it):
    return {(a,) for a in it}

def ksets(pts, k):
    return singles(map(cast_mask, combinations(pts, k)))

cast_mask = mask

def projective_local(full_group):
    if full_group:
        generators = [bytes.maketrans(bytes(I), bytes(p)) for p in (trans, invmap)]
        identity = bytes(I)
        pts, seen = [identity], {identity}
        for a in pts:
            for t in generators:
                b = a.translate(t)
                if b not in seen:
                    seen.add(b)
                    pts.append(b)
        assert len(pts) == 6072
    else:
        pts = [bytes([(a*i+b) % 23 for i in range(23)] + [inf])
               for a in sorted({i*i % 23 for i in range(1, 23)}) for b in range(23)]
        assert len(set(pts)) == 253
    return Counter(shape(p) for p in pts)

def geometric_marks(G, objects, reps):
    masks = {a for obj in objects for a in obj}
    def action(p):
        f = {a: mapmask(p, a) for a in masks}
        return lambda obj: tuple(sorted(f[a] for a in obj))
    genacts = [action(s.array_form) for s in G.generators]
    for f in genacts:
        assert all(f(o) in objects for o in objects)
    first = next(iter(objects))
    orb, visited = [first], {first}
    for o in orb:
        for f in genacts:
            b = f(o)
            if b not in visited:
                visited.add(b)
                orb.append(b)
    assert len(orb) == len(objects)
    marks = {}
    for typ, p in reps.items():
        f = action(p)
        marks[typ] = sum(f(o) == o for o in orb)
    return marks

def audit(name, G, geometric, localname, local):
    reps, w = cyclic_columns(G)
    N = int(G.order())
    rows = []
    for H, objects in geometric:
        rows.append((H, len(objects), geometric_marks(G, objects, reps)))
    h = sum(local.values())
    assert N % h == 0 and local.keys() <= w.keys()
    index = N // h
    marks = {}
    for c in w:
        marks[c], r = divmod(index * local[c], w[c])
        assert r == 0
    rows.append((localname, index, marks))
    results = []
    for H, index, marks in rows:
        assert marks[shape(I)] == index and sum(w[c]*marks[c] for c in w) == N
        omitted = tuple((c,w[c]) for c in w if not marks[c])
        D = sum(v for _,v in omitted)
        results.append((Fraction(D,N), H, index, D, omitted))
    print(name, "ATLAS maximal subgroup classes", len(rows))
    for frac,H,index,D,omitted in sorted(results):
        print(" ", H, "degree", index, "D", D, "delta", frac, "margin", 325*D-89*N)
        if frac == min(r[0] for r in results) or 325*D <= 89*N:
            print("  omitted (cycle shape on 24 coordinates, generator mass):", omitted)
    print(" minimum gap", min(r[0] for r in results) - Fraction(89,325), flush=True)

audit("M24", M24,
      [("point", ksets(points,1)), ("duad", ksets(points,2)),
       ("octad", singles(octads)), ("dodecad pair", pairs12),
       ("sextet", sextets), ("triad of points", ksets(points,3)), ("octad trio", trios)],
      "PSL2(23)", projective_local(True))

audit("M23", M23,
      [("point", ksets(range(23),1)), ("duad", ksets(range(23),2)),
       ("heptad", singles(w for w in octads if w >> inf)),
       ("octad", singles(w for w in octads if not w >> inf)),
       ("dodecad pair", pairs12), ("triad of points", ksets(range(23),3))],
      "23:11", projective_local(False))
```
