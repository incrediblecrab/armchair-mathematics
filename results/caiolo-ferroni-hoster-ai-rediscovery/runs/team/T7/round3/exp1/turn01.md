```python
from collections import Counter, namedtuple
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb

def elements(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def ambient(r):
    top = (1 << (1 << r)) - 1
    covers, level = {}, {1}  # Bit 0 represents the zero vector.
    for _ in range(r):
        following = set()
        for u in level:
            basis_span = tuple(elements(u))
            left, edges = top ^ u, []
            while left:
                w = (left & -left).bit_length() - 1
                coset = sum(1 << (v ^ w) for v in basis_span)
                left ^= coset
                edges.append((coset, u | coset))
                following.add(u | coset)
            covers[u] = edges
        level = following
    return top, covers

def core_group(r, core):
    result = []
    for p in permutations(range(r)):
        def image(v):
            return sum(1 << p[i] for i in elements(v))
        if {image(v) for v in core} == core:
            result.append(tuple(map(image, range(1 << r))))
    return result

def disc(p):
    a, b, d = p
    return b*b - 4*a*d

def chow(r, g):
    return tuple(sum(a * comb(r-1-2*i, j-i) for i, a in enumerate(g)
                     if 0 <= j-i <= r-1-2*i) for j in range(r))

def independent_check(levels, r, g):
    # Propositions 4.6–4.7, independently of labels and ascent counting.
    for x in (0, 1, 2):
        kernel = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(r+1)]
        aug = [(1, 0, 1)]
        for j in range(1, r+1):
            layer = [(v, j, -sum(kernel[j-i]*a for u, i, a in aug if u & v == u))
                     for v in levels[j]]
            aug.extend(layer)
        h = sum((-x)**(r-i)*a for _, i, a in aug)
        assert h == sum(a*x**i for i, a in enumerate(chow(r, g)))

def compute(cols, r, top, ambient_covers, check):
    ground = sum(1 << v for v in cols)
    levels, edges = [{1}], {}
    for _ in range(r-1):
        following = set()
        for u in levels[-1]:
            e = []
            for coset, v in ambient_covers[u]:
                new = coset & ground
                if new:
                    e.append((v, new & -new))
                    following.add(v)
            edges[u] = e
        levels.append(following)
    levels.append({top})
    terms, tails = [], {}
    for f in levels[r-2]:
        tails[f] = []
        for h, b in edges[f]:
            acc = [0, 0, 0]
            terms.append((f, h, acc))
            outside = ground & ~h
            if b > (outside & -outside):
                tails[f].append((b, acc))

    def visit(u, depth, last, up, k):
        if depth == r-2:
            for b, acc in tails[u]:
                inc = last < b
                if not (inc and up):
                    acc[k+inc] += 1
        else:
            for v, label in edges[u]:
                inc = last < label
                if not (inc and up):
                    visit(v, depth+1, label, inc, k+inc)

    visit(1, 0, ground+1, False, 0)
    g = tuple(sum(p[i] for _, _, p in terms) for i in range(3))
    if check or disc(g) < 0:
        independent_check(levels, r, g)
    loc, zeros = {}, 0
    for f, h, p in terms:
        if any(p):
            loc.setdefault(tuple(p), (f & ground, h & ground))
        else:
            zeros += 1
    return g, loc, len(terms), zeros

@cache
def bad_weight(p, q):
    # disc(p + z*q) = A*z^2 + B*z + C.
    A, C = disc(q), disc(p)
    B = 2*p[1]*q[1] - 4*(p[0]*q[2] + p[2]*q[0])
    if C < 0:
        z = Fraction(1)
        while A*z*z+B*z+C >= 0:
            z /= 2
        return z
    if A < 0:
        z = 1
        while A*z*z+B*z+C >= 0:
            z *= 2
        return Fraction(z)
    if B < 0:
        if A == 0:
            return Fraction(C//(-B) + 1)
        if B*B > 4*A*C:
            return Fraction(-B, 2*A)
    return None

Row = namedtuple("Row", "ext rep g types total zeros localbad")
for r in (5, 6):
    core = {1 << i for i in range(r)} | {3, 5, (1 << r)-2}
    unused = sorted(set(range(1, 1 << r)) - core)
    group = core_group(r, core)
    top, covers = ambient(r)
    rows, polys, reported = [], {}, set()
    for k in range(3):
        for ext in combinations(unused, k):
            rep = min(tuple(sorted(p[v] for v in ext)) for p in group)
            cols = sorted(core | set(ext))
            g, loc, n, zeros = compute(cols, r, top, covers, ext in ((), (6, 7)))
            if rep == ext:
                polys[rep] = g
            assert g == polys[rep]
            types = tuple(sorted(loc))
            bad = next(((p, q, z) for p, q in combinations(types, 2)
                        if (z := bad_weight(p, q)) is not None), None)
            single = next((p for p in types if disc(p) < 0), None)
            localbad = bool(bad or single)
            rows.append(Row(ext, rep, g, types, n, zeros, localbad))
            if localbad and (rep == ext) not in reported:
                reported.add(rep == ext)
                def flats(p):
                    return tuple(tuple(elements(mask)) for mask in loc[p])
                if bad:
                    p, q, z = bad
                    print("LOCAL WITNESS", r, cols, p, flats(p), q, flats(q), z,
                          "disc", disc(tuple(a+z*b for a,b in zip(p,q))), flush=True)
                else:
                    print("SINGLE LOCAL WITNESS", r, cols, single, flats(single), flush=True)
            if (disc(g) < 0 and rep == ext) or ext in ((), (6, 7)):
                print("MATRIX", r, cols, "G", g, "H*", chow(r, g), "D", disc(g), flush=True)

    print("RANK", r, "coordinate stabilizer order", len(group))
    for k in range(3):
        selected = [s for s in rows if len(s.ext)==k and s.rep==s.ext]
        lo = min(selected, key=lambda s: disc(s.g))
        close = min(selected, key=lambda s: Fraction(disc(s.g), s.g[1]**2))
        print("extensions", k, "orbits", len(selected), "distinct G", len({s.g for s in selected}),
              "min D (ext,G,D)", (lo.ext, lo.g, disc(lo.g)),
              "min D/g1^2 (ext,G,ratio)", (close.ext, close.g, Fraction(disc(close.g), close.g[1]**2)))
    for name, selected in (("representatives", [s for s in rows if s.rep==s.ext]), ("all labeled", rows)):
        shapes = sorted({p for s in selected for p in s.types})
        candidates = sorted({Fraction(h,k) for k in range(1,31) for h in range(1,31)},
                            key=lambda q:(q.numerator+q.denominator, q.denominator))
        def max_value(q):
            return max(a-q*b+q*q*d for a,b,d in shapes)
        sep = next((q for q in candidates if max_value(q)<0), None)
        if sep is None:
            sep = next((q for q in candidates if max_value(q)<=0), None)
        print(name, "matrices", len(selected), "pairs", sum(s.total for s in selected),
              "zero pairs", sum(s.zeros for s in selected), "distinct nonzero P", len(shapes),
              "positive G coefficients", all(min(s.g)>0 for s in selected),
              "full D signs", dict(Counter((disc(s.g)>0)-(disc(s.g)<0) for s in selected)),
              "locally failing matrices", sum(s.localbad for s in selected),
              "common separator (t,max P(t))", None if sep is None else (-sep, max_value(sep)),
              flush=True)
```
