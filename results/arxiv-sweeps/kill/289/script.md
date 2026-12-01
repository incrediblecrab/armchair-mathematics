```python
import time

DEADLINE = time.monotonic() + 875

import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd, prod


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def timed(iterable):
    for item in iterable:
        tick()
        yield item


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(rows):
    """Integer determinant; Bareiss elimination beyond the small base cases."""
    n = len(rows)
    if n == 0:
        return 1
    if n == 1:
        return rows[0][0]
    if n == 2:
        (a, b), (c, d) = rows
        return a * d - b * c
    if n == 3:
        (a, b, c), (d, e, f), (g, h, i) = rows
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    m = [list(r) for r in rows]
    prev = sign = 1
    for k in range(n - 1):
        tick()
        j = next((i for i in range(k, n) if m[i][k]), None)
        if j is None:
            return 0
        if j != k:
            m[k], m[j] = m[j], m[k]
            sign = -sign
        pivot = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (pivot * m[i][j] - m[i][k] * m[k][j]) // prev
        prev = pivot
    return sign * m[-1][-1]


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def incidence(bits):
    return sum(1 << i for i, v in enumerate(bits) if v)


def hull(points):
    d = len(points[0])
    planes = {}
    for group in timed(combinations(points, d)):
        m = [minus(v, group[0]) for v in group[1:]]
        a = tuple((-1)**j * det([r[:j] + r[j+1:] for r in m]) for j in range(d))
        g = gcd(*a)
        if not g:
            continue
        a = tuple(x // g for x in a)
        b = dot(a, group[0])
        s = [dot(a, v) - b for v in points]
        if min(s) < 0 < max(s):
            continue
        if max(s) > 0:
            a, b = tuple(-x for x in a), -b
        planes[a, b] = incidence(x == 0 for x in s)

    vertices = []
    for i, v in enumerate(points):
        common = (1 << len(points)) - 1
        for mask in timed(planes.values()):
            if mask & (1 << i):
                common &= mask
        if common == 1 << i:
            vertices.append(v)
    facets = [incidence(dot(a, v) == b for v in vertices) for a, b in timed(planes)]
    return tuple(vertices), facets, tuple(planes)


def measure(vertices, facets, need_flags):
    """Pulling triangulation in homogeneous integer coordinates (x_num, denom)."""
    full = (1 << len(vertices)) - 1

    @lru_cache(maxsize=512)
    def children(mask):
        cuts = {mask & f for f in timed(facets)}
        cuts.discard(0)
        cuts.discard(mask)
        return tuple(c for c in timed(cuts)
                     if not any(c != e and c & e == c for e in cuts))

    @lru_cache(maxsize=512)
    def flags(mask):
        if mask & (mask - 1) == 0:
            return 1
        return sum(flags(f) for f in timed(children(mask)))

    def volume(mask, apexes):
        tick()
        bit = mask & -mask
        simplex = apexes + (vertices[bit.bit_length() - 1],)
        if mask == bit:
            return Q(abs(det(simplex)), prod(v[-1] for v in simplex))
        return sum(volume(f, simplex) for f in timed(children(mask)) if not f & bit)

    try:
        return volume(full, ()), flags(full) if need_flags else None
    finally:
        children.cache_clear()
        flags.cache_clear()


def differences(vertices):
    return {minus(v, w) for v in timed(vertices) for w in timed(vertices) if v != w}


def polar_volume(vertices):
    # The grid hull contains 0,e_i even when those points aren't extreme.
    # Thus [-1,1]^d, and hence this starting simplex, encloses the polar.
    d = len(vertices[0])
    acts = (1 << (d + 1)) - 1
    poly = [(tuple(2*d-1 if j == i else -1 for j in range(d)) + (1,),
             acts ^ (1 << i)) for i in range(d + 1)]
    cuts = sorted(differences(vertices), key=lambda a: (sum(map(abs, a)), a))
    for k, a in enumerate(timed(cuts), d + 1):
        bit = 1 << k
        inside, outside, boundary = [], [], []
        for v, m in timed(poly):
            slack = v[-1] - dot(a, v[:-1])
            if slack > 0:
                inside.append((v, m, slack))
            elif slack < 0:
                outside.append((v, m, -slack))
            else:
                boundary.append((v, m | bit))
        if not outside:
            continue
        new = boundary + [(v, m) for v, m, _ in inside]
        for p, mp, s in timed(outside):
            for q, mq, t in timed(inside):
                shared = mp & mq
                if shared.bit_count() < d - 1:
                    continue
                # The smallest old face containing p,q is an edge iff it
                # contains no third vertex. This also handles nonsimple vertices.
                if any(m != mp and m != mq and m & shared == shared
                       for _, m in timed(poly)):
                    continue
                r = tuple(t*x + s*y for x, y in zip(p, q))
                g = gcd(*r)
                new.append((tuple(x // g for x in r), shared | bit))
        poly = new

    masks = {}
    for i, (_, m) in enumerate(timed(poly)):
        while m:
            tick()
            b = m & -m
            masks[b] = masks.get(b, 0) | (1 << i)
            m ^= b
    return measure([v for v, _ in poly], tuple(masks.values()), False)[0]


O, S = ("point",), ("segment",)
# x = Cartesian product, + = centered free sum, j = affine join.
# A join uses (A,0,0) and (0,B,1) in complementary coordinate blocks.


@lru_cache(maxsize=512)
def stats(e):
    """Dimension, vertex count, d! vol(P), d! vol((P-P)^polar), flag count."""
    tick()
    if e == O:
        return 0, 1, 1, 1, 1
    if e == S:
        return 1, 2, 2, 1, 2
    op, left, right = e
    a, n, v, w, f = stats(left)
    b, m, V, W, F = stats(right)
    d = a + b
    c = comb(d, a)
    if op == "x":
        # Difference bodies multiply; the polar of a product is a free sum.
        # Flags interleave the dimension increases in the two factors.
        return d, n*m, c*v*V, w*W, c*f*F
    if op == "+":
        # Only whole, origin-symmetric Hanner factors occur here. The
        # difference body is twice the free sum; polarity exchanges + and x.
        return d, n+m, v*V, c*w*W, c*f*F
    # In the join chart, all pair-difference inequalities say:
    # width_A(u),width_B(v) <= 1, with an interval of allowed last coordinates
    # of length 2-width_A(u)-width_B(v). The mean width on {width_A<=1}
    # is a/(a+1), by homogeneity. Integration gives the coefficient below.
    # Independently, join flags interleave the two chains INCLUDING their
    # steps out of the empty face. Join volume follows by simplex integration.
    c = comb(d + 2, a + 1)
    return d + 1, n+m, v*V, c*w*W, c*f*F


def trees(d, whole):
    """Stream reduced expressions; swap-equivalent factor orders need only one representative."""
    tick()
    if d <= 1:
        if d or not whole:
            yield S if d else O
        return
    for op in (("x", "+") if whole else ("x", "+", "j")):
        total = d - int(op == "j")
        for a in range(int(op != "j"), total // 2 + 1):
            b = total - a
            for l in timed(trees(a, whole or op == "+")):
                for r in timed(trees(b, whole or op == "+")):
                    if a != b or l <= r:
                        yield op, l, r


def vertices_of(e):
    tick()
    if e == O:
        yield ()
    elif e == S:
        yield (-1,)
        yield (1,)
    else:
        op, l, r = e
        if op == "x":
            for v in timed(vertices_of(l)):
                for w in timed(vertices_of(r)):
                    yield v + w
        else:
            a, b = stats(l)[0], stats(r)[0]
            for v in timed(vertices_of(l)):
                yield v + (0,)*b + ((0,) if op == "j" else ())
            for w in timed(vertices_of(r)):
                yield (0,)*a + w + ((1,) if op == "j" else ())


def scaled(k, u):
    return tuple(k*x for x in u)


def faces(h):
    """Each nonempty exposed face: its rational chart, exposing normal, support value."""
    tick()
    d = stats(h)[0]
    yield h, (0,)*d, 0  # Strictly include the whole host as a face.
    if h == S:
        yield O, (-1,), 1
        yield O, (1,), 1
        return
    op, l, r = h
    a, b = stats(l)[0], stats(r)[0]
    if op == "x":
        for L, u, s in timed(faces(l)):
            for R, v, t in timed(faces(r)):
                if s or t:
                    e = R if L == O else L if R == O else ("x", L, R)
                    yield e, u + v, s + t
    else:
        for L, u, s in timed(faces(l)):
            if not s:
                continue
            yield L, u + (0,)*b, s
            for R, v, t in timed(faces(r)):
                if t:
                    yield ("j", L, R), scaled(t, u) + scaled(s, v), s*t
        for R, v, t in timed(faces(r)):
            if t:
                yield R, (0,)*a + v, t


# Strict reading: nonmembership means NO host in ANY dimension. A bounded
# list of hosts cannot certify it. The dimension-bounded face grammar in
# trees(d,False) is exhaustive: a product face is a product of faces; a
# proper free-sum face is one proper factor face or the join of two such
# faces (compare the two support values). Single factors and point products
# can be dropped. A remaining whole free sum has two whole Hanner factors.
# Conversely any join of realizable faces is realizable: promote each host
# H to H x S, placing the face at its +1 end, then expose both sides of their
# free sum at equal positive height. Thus even unbounded host dimension
# introduces no further d-dimensional affine types.
def realize(e):
    tick()
    if e == O:
        return S, (1,), 1
    if e == S or e[0] == "+":
        return e, (0,)*stats(e)[0], 0
    op, l, r = e
    L, u, s = realize(l)
    R, v, t = realize(r)
    if op == "x":
        return ("x", L, R), u + v, s + t
    h = ("+", ("x", L, S), ("x", R, S))
    return h, scaled(t+1, u+(1,)) + scaled(s+1, v+(1,)), (s+1)*(t+1)


def gale(points):
    # At most d+3 vertices. The kernel of the augmented vertex matrix,
    # up to relabeling, determines affine equivalence. Canonicalize a basis
    # of that kernel by trying every ordered independent set of its k rows.
    n, d = len(points), len(points[0])
    k = n - d - 1
    if not k:
        return ()
    rows = [v + (1,) for v in points]
    for ids in timed(combinations(range(n), d + 1)):
        m = [rows[i] for i in ids]
        D = det(m)
        if D:
            break
    else:
        raise ValueError("Unexpected affine rank")
    g = [[] for _ in points]
    for i in range(n):
        if i not in ids:
            for j, p in enumerate(ids):
                g[p].append(-det(m[:j] + [rows[i]] + m[j+1:]))
            for p in range(n):
                if p not in ids:
                    g[p].append(D if p == i else 0)
    if k == 1:
        return min(tuple(sorted(Q(v[0], a) for v in g)) for a, in g if a)
    if k != 2:
        raise ValueError("Grid exceeded its vertex bound")
    best = None
    for (a, b), (c, d0) in timed(permutations(g, 2)):
        z = a*d0 - b*c
        if z:
            key = tuple(sorted((Q(x*d0-y*c, z), Q(a*y-b*x, z)) for x, y in g))
            if best is None or key < best:
                best = key
    return best


@lru_cache(maxsize=256)
def template_key(e):
    # Called only after checking n <= d+3 <= 7.
    return gale(tuple(vertices_of(e)))


@lru_cache(maxsize=128)
def match(d, n, key):
    for e in timed(trees(d, False)):
        if stats(e)[1] == n and template_key(e) == key:
            return e
    return None


# Independent witness verifier: no clipping, Gale keys, pulling triangulations
# or recursive volume/flag identities are used to verify a reported discrepancy.
def lap(m):
    n = len(m)
    if n < 2:
        return m[0][0] if n else 1
    if n == 2:
        return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    tick()
    return sum((-1)**i * x * lap([r[:i] + r[i+1:] for r in m[1:]])
               for i, x in enumerate(m[0]) if x)


def axes(points):
    """Injective coordinate projection on the affine span, by rational row reduction."""
    m = [[Q(x-y) for x, y in zip(v, points[0])] for v in timed(points[1:])]
    piv = []
    for j in timed(range(len(points[0]))):
        k = len(piv)
        p = next((i for i in timed(range(k, len(m))) if m[i][j]), None)
        if p is None:
            continue
        m[k], m[p] = m[p], m[k]
        for i in timed(range(k+1, len(m))):
            if m[i][j]:
                t = m[i][j] / m[k][j]
                m[i] = [x-t*y for x, y in zip(m[i], m[k])]
        piv.append(j)
    return tuple(piv)


def ref_planes(p):
    d = len(p[0])
    result = {}
    for group in timed(combinations(p, d)):
        m = [v+(1,) for v in group]
        a = tuple((-1)**i * lap([r[:i]+r[i+1:] for r in m]) for i in range(d+1))
        if not any(a[:-1]):
            continue
        s = [dot(a, v+(1,)) for v in timed(p)]
        if min(s) < 0 < max(s):
            continue
        if max(s) > 0:
            a = scaled(-1, a)
        result[incidence(x == 0 for x in s)] = (a[:-1], -a[-1])
    return result


def ref_polar(p):
    d = len(p[0])
    cuts = sorted({tuple(x-y for x, y in zip(a, b))
                   for a in timed(p) for b in timed(p) if a != b})
    points = {}
    for m in timed(combinations(cuts, d)):
        D = lap(m)
        if not D:
            continue
        u = tuple(lap([r[:i]+(1,)+r[i+1:] for r in m]) for i in range(d))
        if D < 0:
            D, u = -D, scaled(-1, u)
        if all(dot(c, u) <= D for c in timed(cuts)):
            points[tuple(Q(x, D) for x in u)] = None
    v = tuple(points)
    masks = {incidence(dot(c, x) == 1 for x in timed(v)) for c in timed(cuts)}
    return v, tuple(masks - {0})


def ref_measure(p, masks):
    # Subdivide using one relative-interior barycenter per face. Every full
    # chain contributes exactly one simplex, even for nonsimplicial faces.
    d = len(p[0])
    root = (1 << len(p)) - 1
    extreme = 0
    flags = 0
    volume = Q(0)

    @lru_cache(maxsize=512)
    def block(m):
        q = [v for i, v in enumerate(timed(p)) if m & (1 << i)]
        return len(axes(q)), tuple(Q(sum(col), len(q)) for col in zip(*q))

    @lru_cache(maxsize=512)
    def below(m, k):
        cuts = {m & f for f in timed(masks)}
        return tuple(s for s in timed(cuts) if s and s != m and block(s)[0] == k-1)

    def visit(m, k, previous):
        nonlocal extreme, flags, volume
        tick()
        dim, center = block(m)
        if dim != k:
            raise ValueError("Bad face rank in verification")
        if k:
            for f in timed(below(m, k)):
                visit(f, k-1, previous+(center,))
        else:
            extreme |= m
            flags += 1
            volume += abs(lap([minus(v, center) for v in previous]))

    try:
        visit(root, d, ())
        if not flags or not volume:
            raise ValueError("Empty subdivision in verification")
        return volume, flags, tuple(v for i, v in enumerate(p) if extreme & (1 << i))
    finally:
        below.cache_clear()
        block.cache_clear()


def ref_types(d, whole=False):
    # Independent exhaustive enumeration; no factor-order pruning.
    tick()
    if whole:
        if d == 1:
            yield S
        for a in timed(range(1, d)):
            for l in timed(ref_types(a, True)):
                for r in timed(ref_types(d-a, True)):
                    yield "x", l, r
                    yield "+", l, r
    elif d == 0:
        yield O
    else:
        yield from ref_types(d, True)
        for op, total in (("x", d), ("j", d-1)):
            lo = int(op == "x")
            for a in timed(range(lo, total-lo+1)):
                for l in timed(ref_types(a)):
                    for r in timed(ref_types(total-a)):
                        yield op, l, r


def ref_exclude(p):
    # Try all possible images of one affine basis, explicitly, not all
    # permutations at once. Barycentric numerators test the remaining points.
    d, n = len(p[0]), len(p)
    for basis in timed(combinations(p, d+1)):
        m = [x+(1,) for x in basis]
        D = lap(m)
        if D:
            break
    else:
        raise ValueError("No affine basis in verification")
    weights = [tuple(lap(m[:i]+[v+(1,)]+m[i+1:]) for i in range(d+1))
               for v in p if v not in basis]
    for e in timed(ref_types(d)):
        # Stream at most n+1 points even for an obviously oversized template.
        q = []
        for v in timed(vertices_of(e)):
            q.append(v)
            if len(q) > n:
                break
        if len(q) != n:
            continue
        target = {scaled(D, v) for v in q}
        for image in timed(permutations(q, d+1)):
            if not lap([v+(1,) for v in image]):
                continue
            if all(tuple(dot(w, col) for col in zip(*image)) in target for w in weights):
                raise ValueError("Independent verifier found an affine equivalence")


def verify(points=None, host=None, normal=None):
    if host is not None:
        # Check the actual exposed vertex set, not just its predicted type.
        h = max(dot(normal, v) for v in timed(vertices_of(host)))
        raw = []
        for v in timed(vertices_of(host)):
            if dot(normal, v) == h:
                raw.append(v)
                if len(raw) > 64:
                    raise ValueError("Exposed face exceeded verification bound")
        cols = axes(raw)
        points = tuple(tuple(v[i] for i in cols) for v in raw)
    d = len(points[0])
    if not d or len(axes(points)) != d:
        raise ValueError("Candidate is outside the full-dimensional domain")
    planes = ref_planes(points)
    V, F, ext = ref_measure(points, tuple(planes))
    dual, masks = ref_polar(points)
    W = ref_measure(dual, masks)[0]
    equal = V*W == F
    if equal != (host is None):
        raise ValueError("Independent volume and flag verification rejected the candidate")
    witness = dict(d=d, vertices=ext, flags=F, volume=str(V/factorial(d)),
                   polar_difference_volume=str(W/factorial(d)))
    if host is not None:
        witness.update(hanner_host=host, exposing_normal=normal, support=h,
                       coordinate_projection=cols)
    else:
        for a, b in timed(planes.values()):
            levels = sorted({dot(a, v) for v in ext})
            if len(levels) >= 3:
                # Hanner polytopes are two-level: product facets are inherited;
                # free-sum facets combine two support-one facets, whose vertex
                # levels are +/-1 by central symmetry. A facet of a face is
                # cut out by a host facet, so two-levelness passes to faces.
                witness.update(facet_normal=a, facet_offset=b, vertex_levels=levels)
                break
        else:
            ref_exclude(ext)
            witness["nonmembership"] = "Excluded all reduced face expressions by affine-basis enumeration"
    tick()
    return witness


def grid(d, k):
    core = ((0,)*d,) + tuple(tuple(int(i == j) for j in range(d)) for i in range(d))

    def extend(start, left, extra):
        tick()
        if not left:
            yield core + extra
            return
        for code in timed(range(start, 3**d-left+1)):
            v = tuple((code // 3**i) % 3 - 1 for i in range(d))
            if v not in core:
                yield from extend(code+1, left-1, extra+(v,))

    yield from extend(0, k, ())


counts = {}
finished = set()


def search():
    # Cheap recursive face evaluations first; then increasing estimated work
    # per grid hull. Repeated hulls from different input sets still count.
    for d in timed(range(1, 7)):
        key = f"H{d}"
        counts[key] = 0
        for h in timed(trees(d, True)):
            for e, u, _ in timed(faces(h)):
                dim, _, V, W, F = stats(e)
                if dim:
                    if V*W != F:
                        witness = verify(host=h, normal=u)
                        counts[key] += 1
                        return witness
                    counts[key] += 1
        finished.add(key)

    order = sorted((d * comb(d+k+1, d) * comb(d+k+1, 2), d, k)
                   for d in range(2, 5) for k in range(3))
    for _, d, k in timed(order):
        key = f"G({d},{k})"
        counts[key] = 0
        for points in timed(grid(d, k)):
            v, facets, planes = hull(points)
            V, F = measure(tuple(x+(1,) for x in v), facets, True)
            W = polar_volume(v)
            equal = V*W == F
            two_level = all(len({dot(a, x) for x in v}) <= 2 for a, _ in timed(planes))
            e = match(d, len(v), gale(v)) if two_level else None
            if equal != (e is not None):
                if equal:
                    witness = verify(points=points)
                else:
                    h, u, _ = realize(e)
                    witness = verify(host=h, normal=u)
                counts[key] += 1
                return witness
            counts[key] += 1
        finished.add(key)
    return None


def main():
    witness = None
    try:
        witness = search()
        status = "counterexample" if witness is not None else "none_found"
        note = ("A discrepancy was independently verified from the defining inequalities and flags."
                if witness is not None else "No discrepancy occurred in the completed finite search.")
    except Deadline:
        status = "none_found"
        note = "The time limit stopped the search, excluding any unfinished comparison or verification."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."
    checked = (
        "Hn = positive-dimensional (host,face) pairs in trees(n,True)/faces order, "
        "including whole hosts, modulo swaps of host factors; G(d,k) = hulls of "
        "0,e_1,...,e_d and exactly k distinct noncore ternary grid points in "
        "lexicographic order of increasing code tuples (code=sum((x_i+1)*3^i), "
        "zero-based i). Completed prefix lengths, unlisted prefixes zero: "
        + ", ".join(f"{k}={v}" + (" (all)" if k in finished else "")
                    for k, v in counts.items())
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
