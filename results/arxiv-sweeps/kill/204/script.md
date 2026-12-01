```python
from time import monotonic

DEADLINE = monotonic() + 875

import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd


class OutOfTime(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


A3 = ((1, 2, 0), (1, 2, 2), (1, 0, 2))
A4 = ((2, 1, 1, 0), (2, 1, 0, 1), (2, 0, 1, 1))
A6 = ((0, 0, 1, -1, 0, 0),
      (0, 1, 1, 0, 2, 0),
      (0, 1, 0, 1, 0, 2),
      (1, 0, 1, 0, 2, 0),
      (1, 0, 0, 1, 0, 2))
A6P = ((0, 0, 1, 1, 0, 0),) + A6[1:]
A7 = ((0, 0, 1, -1, 2, -2, 2),) + tuple(r + (0,) for r in A6[1:])
TARGETS = (A3, A4, A6, A6P, A7)
SEEDS = (("A6", A6), ("A6+", A6P), ("A7", A7))
VALUES = (0, 1, -1, 2, -2)
STATE_CAP = 4096
CUT_CAP = 48

stats = Counter()
cursor = {}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mutations():
    for k in (1, 2):
        for name, seed in SEEDS:
            n = len(seed[0])
            flat = tuple(x for row in seed for x in row)
            for pos in combinations(range(len(flat)), k):
                tick()
                pools = [tuple(x for x in VALUES if x != flat[i]) for i in pos]
                for vals in product(*pools):
                    tick()
                    a = list(flat)
                    for i, x in zip(pos, vals):
                        a[i] = x
                    yield name, pos, vals, tuple(tuple(a[i:i+n])
                                                 for i in range(0, len(a), n))


def thm(a):
    m, n = len(a), len(a[0])

    @lru_cache(maxsize=768)
    def det(rows, cols):
        tick()
        if not rows:
            return 1
        tail = rows[1:]
        return sum((-1 if j & 1 else 1) * a[rows[0]][c] *
                   det(tail, cols[:j] + cols[j+1:])
                   for j, c in enumerate(cols) if a[rows[0]][c])

    try:
        for k in range(1, min(m, n) + 1):
            for r in combinations(range(m), k):
                tick()
                for c in combinations(range(n), k):
                    tick()
                    d = abs(det(r, c))
                    if d <= 2:
                        continue
                    for i in range(k):
                        for j in range(k):
                            if 2 * det(r[:i] + r[i+1:], c[:j] + c[j+1:]) % d:
                                return False
        return True
    finally:
        det.cache_clear()


def profile(a):
    def profiles(rows):
        return tuple(sorted(tuple(sorted(map(abs, r))) for r in rows))
    return profiles(a), profiles(zip(*a))


@lru_cache(maxsize=1536)
def canonical(a):
    # Quotient only by row/column permutations and sign changes, not transpose.
    m = len(a)
    sig = [tuple(sorted(map(abs, r))) for r in a]
    order = sorted(sig)
    best = None
    cols = tuple(zip(*a))
    for p in permutations(range(m)):
        tick()
        if [sig[i] for i in p] != order:
            continue
        for mask in range(1 << (m - 1)):
            tick()
            # Simultaneously negating all rows can be undone on the columns.
            signs = tuple(-1 if (mask << 1) & (1 << i) else 1 for i in range(m))
            out = []
            for col in cols:
                v = tuple(signs[i] * col[j] for i, j in enumerate(p))
                out.append(min(v, neg(v)))
            key = tuple(sorted(out))
            if best is None or key < best:
                best = key
    return tuple(zip(*best))


def moves(a):
    m, n = len(a), len(a[0])
    # Dimensions never increase; every target needs at least three of each.
    if m > 3:
        for i in range(m):
            yield a[:i] + a[i+1:]
    if n > 3:
        for j in range(n):
            yield tuple(r[:j] + r[j+1:] for r in a)
    for i, row in enumerate(a):
        tick()
        if any(row) and all(x % 2 == 0 for x in row):
            yield a[:i] + (tuple(x // 2 for x in row),) + a[i+1:]
        for j, p in enumerate(row):
            if abs(p) != 1:
                continue
            # At -1, use allowed sign changes to pivot at +1. The displayed
            # coordinates put the result back in its original row/column slots.
            yield tuple(tuple(
                -p if (k, t) == (i, j) else
                p * a[k][t] if k == i or t == j else
                a[k][t] - p * a[k][j] * row[t]
                for t in range(n)) for k in range(m))


def minor_search(a, forbidden):
    root = canonical(a)
    if root in forbidden:
        return "present", None
    seen = {root}
    stack = [moves(root)]
    while stack:
        tick()
        child = next(stack[-1], None)
        if child is None:
            stack.pop()
            continue
        key = canonical(child)
        if key in forbidden:
            return "present", None
        if key not in seen:
            if len(seen) >= STATE_CAP:
                return "undecided", None
            seen.add(key)
            stack.append(moves(key))
    return "absent", seen


def boxes(n):
    b = (0, 2, 1, 1, 0)
    c = (2, 4, 3, 3, 2)
    l = (-1, 0, -1, 0, -1, -1) + ((-1,) if n == 7 else ())
    u = (1, 2, 1, 2, 2, 2) + ((2,) if n == 7 else ())
    yield b, c, l, u
    v = b + c + l + u
    for i in range(len(v)):
        for s in (-1, 1):
            tick()
            w = v[:i] + (v[i] + s,) + v[i+1:]
            yield w[:5], w[5:10], w[10:10+n], w[10+n:]


def directions(n):
    # Deterministic support probes, not a purported finite test for EJ.
    yield (1,) * n
    yield (-1,) * n
    z = 202611
    for k in range(5):
        d = []
        for j in range(n):
            z = (1664525 * z + 1013904223) % (1 << 32)
            d.append(z % 31 - 15)
        yield tuple(d)
        yield neg(d)


def lp(rows, rhs, lower, objective):
    """Exact basic optimum, or None for infeasibility; x = lower + y, y >= 0."""
    m, n = len(rows), len(lower)
    t = [list(r) + [-1, h - dot(r, lower)] for r, h in zip(rows, rhs)]
    t.append(list(neg(objective)) + [0, 0])
    t.append([0] * n + [1, 0])
    basic = list(range(n, n + m))
    nonbasic = list(range(n)) + [-1]
    den = 1

    def pivot(r, s):
        nonlocal den
        tick()
        old = t[r]
        p = old[s]
        # Dictionary numerators are signed basis minors with common positive
        # denominator |det B|. A basis exchange gives these exact divisions.
        for i, row in enumerate(t):
            tick()
            if i == r:
                v = old[:]
                v[s] = den
            else:
                h = row[s]
                v = [(p * x - h * y) // den for x, y in zip(row, old)]
                v[s] = -h
            t[i] = v if p > 0 else [-x for x in v]
        den = abs(p)
        basic[r], nonbasic[s] = nonbasic[s], basic[r]

    def optimize(objrow):
        while True:
            tick()
            s = min((j for j, v in enumerate(nonbasic)
                     if v != -1 and t[objrow][j] < 0),
                    key=nonbasic.__getitem__, default=None)
            if s is None:
                return
            r = None
            for i in range(m):
                if t[i][s] <= 0:
                    continue
                if r is None:
                    r = i
                else:
                    cmp = t[i][-1] * t[r][s] - t[r][-1] * t[i][s]
                    if cmp < 0 or (cmp == 0 and basic[i] < basic[r]):
                        r = i
            require(r is not None, "unexpected unbounded simplex objective")
            pivot(r, s)

    r = min(range(m), key=lambda i: (t[i][-1], basic[i]))
    if t[r][-1] < 0:
        pivot(r, n)
        optimize(m + 1)
        if t[m + 1][-1] != 0:
            return None
        if -1 in basic:
            r = basic.index(-1)
            s = next(j for j in range(n + 1) if t[r][j])
            pivot(r, s)
    optimize(m)
    numer = [v * den for v in lower]
    for i, v in enumerate(basic):
        if 0 <= v < n:
            numer[v] += t[i][-1]
    g = den
    for x in numer:
        g = gcd(g, x)
    return tuple(x // g for x in numer), den // g


def violated_cut(H, h, x, q):
    # For even row sum and odd RHS sum the cut fails iff total slack < 1.
    # Nonnegative slacks permit pruning without storing a parity catalogue.
    n = len(x)
    odd = 1 << n
    short = []
    for i, (row, bound) in enumerate(zip(H, h)):
        s = q * bound - dot(row, x)
        require(s >= 0, "simplex point outside original constraints")
        if s < q:
            parity = ((bound & 1) << n) | sum((v & 1) << j
                                              for j, v in enumerate(row))
            short.append((s, parity, i))
    short.sort()

    def visit(start, room, par, chosen):
        tick()
        if par == odd:
            return chosen
        for k in range(start, len(short)):
            tick()
            slack, mask, i = short[k]
            if slack >= room:
                break
            hit = visit(k + 1, room - slack, par ^ mask, chosen | (1 << i))
            if hit:
                return hit
        return 0

    hit = visit(0, q, 0, 0)
    if not hit:
        return None
    ids = [i for i in range(len(H)) if hit & (1 << i)]
    row = tuple(sum(H[i][j] for i in ids) // 2 for j in range(n))
    return row, sum(h[i] for i in ids) // 2


def probe_box(a, bounds):
    b, c, l, u = bounds
    I = identity(len(l))
    H = a + tuple(map(neg, a)) + I + tuple(map(neg, I))
    h = c + neg(b) + u + neg(l)
    rows, rhs = list(H), list(h)
    for di, objective in enumerate(directions(len(l))):
        tick()
        cursor["direction"] = di
        while True:
            tick()
            ans = lp(rows, rhs, l, objective)
            if ans is None:
                stats["empty_relaxations"] += 1
                return None
            x, q = ans
            if q == 1:
                stats["integral_optima"] += 1
                break
            # Separate ONLY sums of original constraints: no higher CG rounds.
            cut = violated_cut(H, h, x, q)
            if cut is not None:
                if len(rows) - len(H) >= CUT_CAP:
                    stats["cut_capped_boxes"] += 1
                    return None
                r, s = cut
                require(dot(r, x) > q * s, "nonseparating cut")
                rows.append(r)
                rhs.append(s)
                continue
            # A basic point is a vertex of the relaxation. All its tight
            # normals together expose it uniquely, also over the smaller P'.
            tight = [r for r, s in zip(rows, rhs) if dot(r, x) == q * s]
            w = tuple(sum(col) for col in zip(*tight))
            require(len(w) == len(x), "missing active constraints at vertex")
            upper = (dot(w, x) - 1) // q
            return x, q, w, upper
    return None


# Independent verification: rational Gauss-Jordan, optimal normal cones for
# the definition of P', integer-box enumeration, and a minor closure audit.
def inverse(a):
    n = len(a)
    t = [[Fraction(x) for x in row + e] for row, e in zip(a, identity(n))]
    for j in range(n):
        tick()
        p = next((i for i in range(j, n) if t[i][j]), None)
        if p is None:
            return None
        t[j], t[p] = t[p], t[j]
        d = t[j][j]
        t[j] = [x / d for x in t[j]]
        for i in range(n):
            k = t[i][j]
            if i != j and k:
                t[i] = [x - k * y for x, y in zip(t[i], t[j])]
    return tuple(tuple(row[n:]) for row in t)


def verify_geometry(a, bounds, candidate):
    b, c, l, u = bounds
    x, q, w, upper = candidate
    m, n = len(a), len(l)
    require(q > 0 and len(x) == len(w) == n and len(u) == n and
            len(b) == len(c) == m and all(len(r) == n for r in a),
            "dimension or denominator mismatch")
    require(all(type(v) is int for row in a + bounds + (x, w, (q, upper))
                for v in row), "nonintegral certificate data")

    for k in range(1, min(m, n) + 1):
        for rs in combinations(range(m), k):
            tick()
            for cs in combinations(range(n), k):
                tick()
                inv = inverse(tuple(tuple(a[i][j] for j in cs) for i in rs))
                require(inv is None or all(v.denominator in (1, 2)
                                           for row in inv for v in row),
                        "failed independent total half-modularity check")

    normals, low, high = a + identity(n), b + l, c + u
    require(all(s * q <= dot(r, x) <= t * q
                for r, s, t in zip(normals, low, high)), "point not in P")
    require(dot(w, x) > q * upper, "separator does not separate point")
    integer_count = 0
    for z in product(*(range(v, t + 1) for v, t in zip(l, u))):
        tick()
        if all(s <= dot(r, z) <= t for r, s, t in zip(a, b, c)):
            integer_count += 1
            require(dot(w, z) <= upper, "separator excludes an integer point")

    # For any integral objective, maximize it at a vertex of bounded P.
    # It is a nonnegative combination of an independent active row basis
    # (extend by zero coefficients if necessary). Its multipliers are half
    # integral: adjoining signed unit rows preserves the inverse condition.
    # Subtracting the integer parts leaves half a subset of the basis rows.
    # Checking the floor of the TRUE support for each such integral residual
    # objective suffices: the subtracted rows are tight with integral RHS.
    # This includes lower-dimensional P and is independent of the cut oracle.
    found_vertex = False
    for ids in combinations(range(m + n), n):
        tick()
        basis = tuple(normals[i] for i in ids)
        inv = inverse(basis)
        if inv is None:
            continue
        require(all((2 * v).denominator == 1 for r in inv for v in r),
                "basis inverse not half integral")
        twice_inv = tuple(tuple(int(2 * v) for v in r) for r in inv)
        for side in product((0, 1), repeat=n):
            tick()
            rhs = tuple((high if s else low)[i] for i, s in zip(ids, side))
            vertex2 = tuple(dot(r, rhs) for r in twice_inv)
            if not all(2 * s <= dot(r, vertex2) <= 2 * t
                       for r, s, t in zip(normals, low, high)):
                continue
            found_vertex = True
            active = tuple(r if s else neg(r) for r, s in zip(basis, side))
            for mask in range(1, 1 << n):
                tick()
                obj2 = tuple(map(sum, zip(*(active[j] for j in range(n)
                                            if mask & (1 << j)))))
                if any(v % 2 for v in obj2):
                    continue
                obj = tuple(v // 2 for v in obj2)
                support_floor = dot(obj, vertex2) // 2
                require(dot(obj, x) <= q * support_floor,
                        "violated rounded support in independent check")
    require(found_vertex, "no feasible basis found")
    return integer_count


def equivalent(a, b):
    # Direct matching, without the search's canonical keys.
    if a == b:
        return True
    if profile(a) != profile(b):
        return False

    def oriented(v):
        return neg(v) if next((x for x in v if x), 1) < 0 else v

    target = sorted(oriented(col) for col in zip(*b))
    ra = [sorted(map(abs, r)) for r in a]
    rb = [sorted(map(abs, r)) for r in b]
    for p in permutations(range(len(a))):
        tick()
        if any(ra[i] != r for i, r in zip(p, rb)):
            continue
        for signs in product((-1, 1), repeat=len(a)):
            tick()
            rows = [a[i] if s == 1 else neg(a[i]) for i, s in zip(p, signs)]
            if sorted(oriented(col) for col in zip(*rows)) == target:
                return True
    return False


def verify_minors(a, certificate):
    # Prove the union of the certified orbits is closed, up to dimensions
    # already too small. Permutations/signs preserve each orbit. Moving them
    # past a pivot just relabels the pivot and changes output signs.
    buckets = defaultdict(list)
    for state in certificate:
        tick()
        buckets[profile(state)].append(state)

    @lru_cache(maxsize=768)
    def covered(state):
        tick()
        return any(equivalent(state, other)
                   for other in buckets.get(profile(state), ()))

    try:
        require(covered(a), "initial matrix missing from minor certificate")
        for f in TARGETS:
            tick()
            require(not covered(f), "forbidden matrix in minor certificate")
        for state in certificate:
            tick()
            m, n = len(state), len(state[0])
            for i in range(m):
                tick()
                row = state[i]
                if m > 3:
                    require(covered(tuple(state[k] for k in range(m) if k != i)),
                            "missing row deletion")
                if all(v % 2 == 0 for v in row):
                    half = tuple(tuple(v // 2 for v in r) if k == i else r
                                 for k, r in enumerate(state))
                    require(covered(half), "missing row halving")
                for j, s in enumerate(row):
                    tick()
                    if abs(s) != 1:
                        continue
                    # Literally move the chosen entry to (0,0), sign its row
                    # to make it +1, and apply the block formula in the question.
                    cs = [t for t in range(n) if t != j]
                    beta = tuple(s * row[t] for t in cs)
                    out = [(-1,) + beta]
                    for k, r in enumerate(state):
                        if k != i:
                            alpha = r[j]
                            out.append((alpha,) + tuple(r[t] - alpha * v
                                                        for t, v in zip(cs, beta)))
                    require(covered(tuple(out)), "missing unit pivot")
            if n > 3:
                for j in range(n):
                    tick()
                    child = tuple(tuple(x for k, x in enumerate(r) if k != j)
                                  for r in state)
                    require(covered(child), "missing column deletion")
    finally:
        covered.cache_clear()


def inspect_matrix(a, forbidden, known_profiles):
    if profile(a) in known_profiles and canonical(a) in forbidden:
        stats["template_orbits_skipped"] += 1
        return None
    if all(sum(map(abs, r)) <= 2 for r in a):
        stats["known_row_norm_cases_skipped"] += 1
        return None
    if not thm(a):
        stats["non_THM"] += 1
        return None
    stats["THM_survivors"] += 1
    for bi, bounds in enumerate(boxes(len(a[0]))):
        tick()
        cursor.update(box=bi, direction=None, phase="support probes")
        result = probe_box(a, bounds)
        if result is None:
            stats["boxes_finished_without_candidate"] += 1
            continue
        # The minor condition is independent of the bounds. Delay this more
        # expensive test until there is an actual geometric candidate.
        cursor["phase"] = "minor closure"
        verdict, cert = minor_search(a, forbidden)
        if verdict != "absent":
            stats["minor_" + verdict] += 1
            return None
        cursor["phase"] = "independent verification"
        count = verify_geometry(a, bounds, result)
        verify_minors(a, cert)
        b, c, l, u = bounds
        x, q, w, upper = result
        return dict(A=a, b=b, c=c, l=l, u=u,
                    point={"numerator": x, "denominator": q},
                    integer_hull_inequality={"normal": w, "upper": upper},
                    feasible_integer_point_count=count,
                    closed_minor_orbit_count=len(cert))
    return None


def main():
    status, witness = "none_found", None
    note = "No counterexample was verified by the completed support probes."
    try:
        forbidden = {canonical(f) for f in TARGETS}
        known_profiles = {profile(f) for f in TARGETS}
        # Strict reading: only even ROWS may be halved, and zero minor moves
        # are allowed. Search the minor-free/non-EJ direction of the iff.
        # One bad integral RHS tuple suffices; no list of successful probes,
        # boxes, or objectives is treated as establishing the universal EJ property.
        for name, pos, vals, a in mutations():
            tick()
            cursor.clear()
            cursor.update(seed=name, flat_positions=pos, replacements=vals,
                          phase="matrix screening")
            witness = inspect_matrix(a, forbidden, known_profiles)
            if witness is not None:
                status = "counterexample"
                note = "The verified minor-free THM matrix has a point in P' strictly separated from every feasible integer point."
                break
            stats["finished_mutation_tuples"] += 1
            cursor.clear()
    except OutOfTime:
        note = "The wall-time cutoff ended the search without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Search or certificate verification failed: " + str(exc).rstrip(".") + "."

    checked = (
        "Prefix of mutation tuples: 1 then 2 changes; seeds A6,A6+,A7 in order; "
        "lexicographic zero-based row-major positions; replacement order 0,1,-1,2,-2 "
        "omitting the original entry. Finished tuples used the script's screening "
        "and early exits: template/norm skip, exact THM filter, then base bounds "
        "followed by -1,+1 on each coordinate of (b,c,l,u) in order, 12 ordered "
        "support directions per box unless infeasible, cut-capped, or a fractional "
        "vertex triggered minor search. A capped minor search is undecided. "
        "Counts=" + json.dumps(dict(stats), sort_keys=True) +
        "; active tuple and zero-based box/direction, if started=" +
        json.dumps(cursor, sort_keys=True)
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
