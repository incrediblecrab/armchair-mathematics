```python
#!/usr/bin/env python3
"""Search cyclic two-layer graphs with independently inflated and wired fibres.

A base vertex is (layer, x), x in Z/m. Jump sets are specified by the
additive orders of their elements. Each base vertex is replaced by t clones;
each base edge becomes a complete bipartite graph. In layer i, partition
the t clones into h_i equal groups and use edge flags p_i within groups
and q_i between groups. All admissible t are tested, without a size cutoff.
"""

import time

START = time.monotonic()
DEADLINE = START + 810

import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def timed(items):
    for item in items:
        tick()
        yield item


def lcm(a, b):
    return a // gcd(a, b) * b


MODULI = sorted(
    {2**a for a in range(1, 12)}
    | {3 * 2**a for a in range(10)}
    | {5 * 2**a for a in range(9)}
    | {15, 30, 60, 120, 240, 360, 720}
)
SHAPES = [(1, 0, 0), (1, 1, 1)] + [
    (h, p, 1 - p) for h in (2, 3, 4, 6) for p in (0, 1)
]
completed = 0
last = None
verifying = None


def base_data(m):
    div = [d for d in timed(range(1, m + 1)) if m % d == 0]
    mu, phi = {1: 1}, {1: 1}
    for d in div[1:]:
        smaller = [e for e in div if e < d and d % e == 0]
        mu[d] = -sum(mu[e] for e in smaller)
        phi[d] = d - sum(phi[e] for e in smaller)

    atoms = frozenset(div[1:])
    rims = {frozenset(), atoms}
    spokes = {(1, m)}
    for d in div:
        subgroup = frozenset(e for e in atoms if d % e == 0)
        rims.update((subgroup, atoms - subgroup))
        spokes.add(tuple(sorted(subgroup | {1})))
        if d > 1:
            rims.update((frozenset([d]), atoms - {d}))
    if m <= 60:
        for pair in combinations(div[1:], 2):
            rims.update((frozenset(pair), atoms.difference(pair)))
    rims = sorted(tuple(sorted(s)) for s in rims)
    spokes = sorted(spokes)

    # Sum of character k on the elements of additive order e (Ramanujan sum).
    # k=m/f represents all phi(f) characters of order f.
    chars = {
        e: [sum(z * mu[e // z] for z in div if e % z == 0 and k % z == 0)
            for k in (m // f for f in div[1:])]
        for e in timed(div)
    }
    spec = {}
    for s in timed(set(rims) | set(spokes)):
        spec[s] = (
            sum(phi[e] for e in s),
            tuple(sum(chars[e][j] for e in s) for j in range(len(div) - 1)),
        )
    return rims, spokes, spec, [phi[f] for f in div[1:]]


def base_modes(R, T, S, spec, weights):
    r, rx = spec[R]
    t, tx = spec[T]
    s, sx = spec[S]
    da, db = r + s, t + s
    modes = []
    for w, x, y, z in zip(weights, rx, tx, sx):
        a, b = da - x, db - y
        det = a * b - z * z
        if det == 0:
            return None  # Additional Laplacian kernel: disconnected.
        if det < 0:
            raise ArithmeticError("Negative Fourier-block determinant")
        if a != b:
            modes.append((w * (b - a), det, a + b))
    return da, db, modes


def base_difference(modes, m, power):
    # Diagonal A minus diagonal B of L^+ or (L^+)^2. The trivial
    # character contributes equally on both layers, including its zero mode.
    if power == 1:
        return sum((F(w, det) for w, det, tr in modes), F(0)) / m
    return sum((F(w * tr, det * det) for w, det, tr in modes), F(0)) / m


def density(d, shape):
    h, p, q = shape
    return d + q + F(p - q, h)


def correction(d, shape, t, power):
    h, p, q = shape
    return (F(h - 1, (d + q)**power)
            + (t - h) / density(d, shape)**power)


@lru_cache(maxsize=512)
def lines(d):
    # On clone-constant vectors the new Laplacian is t L_base. On
    # group contrasts its eigenvalue is t(d+q); on within-group
    # contrasts it is t*density. Thus t^(k+1) times a diagonal of
    # (L^+)^k is its base diagonal plus correction(..., k).
    coeffs = [(correction(d, sh, 0, 1), 1 / density(d, sh)) for sh in SHAPES]
    scale = 1
    for a, b in coeffs:
        scale = lcm(lcm(scale, a.denominator), b.denominator)
    return scale, [(int(a * scale), int(b * scale)) for a, b in coeffs]


def degree(d, shape, t):
    h, p, q = shape
    size = t // h
    return t * d + p * (size - 1) + q * (t - size)


def grounded_solve(counts, root, sizes):
    """Solve Kirchhoff with every nonroot vertex injecting one unit."""
    n = len(counts)
    keep = [i for i in range(n) if i != root]
    rows = []
    for i in keep:
        rows.append([(sum(counts[i]) if j == i else 0) - counts[i][j]
                     for j in keep] + [1])

    # The grounded quotient is diagonally similar to a positive definite
    # matrix; its leading principal minors are positive. Fraction-free
    # elimination also works on this generally nonsymmetric quotient.
    prev = 1
    for k in timed(range(len(keep) - 1)):
        pivot = rows[k][k]
        if pivot <= 0:
            raise ArithmeticError("Singular or invalid grounded network")
        for i in range(k + 1, len(keep)):
            a = rows[i][k]
            for j in range(k + 1, len(keep) + 1):
                v, rem = divmod(pivot * rows[i][j] - a * rows[k][j], prev)
                if rem:
                    raise ArithmeticError("Inexact grounded elimination")
                rows[i][j] = v
            rows[i][k] = 0
        prev = pivot

    x = [F(0)] * n
    for k in timed(reversed(range(len(keep)))):
        row = rows[k]
        x[keep[k]] = (row[-1] - sum(row[j] * x[keep[j]]
                                    for j in range(k + 1, len(keep)))) / F(row[k])
    N = sum(sizes)
    for i in timed(range(n)):
        if sum(c * (x[i] - x[j]) for j, c in enumerate(counts[i])) != (
            1 - N if i == root else 1
        ):
            raise ArithmeticError("Kirchhoff residual is nonzero")
    return x


def direct_column(m, R, T, S, shapes, t, source, explicit):
    """Independent electrical calculation using only the actual edge rule.

    Partition around (source,0,0) by layer and additive order, splitting
    its own clone cell into root, group mates and other groups. Units mod m
    and permutations of groups/clones fixing the root are transitive on
    each part. Hence it suffices to enumerate neighbours of one member.
    """
    order = [m // gcd(x, m) for x in timed(range(m))]
    orders = sorted(set(order))
    freq = {o: order.count(o) for o in orders}
    parts, lookup, sizes = [], {}, []
    for side in (0, 1):
        block = t // shapes[side][0]
        for o in orders:
            spans = [(0, t)]
            if side == source and o == 1:
                spans = [(0, 1), (1, block), (block, t)]
            lookup[side, o] = []
            for lo, hi in spans:
                if lo < hi:
                    i = len(parts)
                    lookup[side, o].append((i, lo, hi))
                    parts.append((side, (m // o) % m, lo))
                    sizes.append(freq[o] * (hi - lo))

    counts = [[0] * len(parts) for _ in parts]
    for i, (side, x, a) in timed(enumerate(parts)):
        h, p, q = shapes[side]
        block = t // h
        left = a // block * block
        for other in (0, 1):
            jumps = S if side != other else (R, T)[side]
            for y in timed(range(m)):
                joined = order[(y - x) % m] in jumps
                local = side == other and x == y
                if not (joined or local):
                    continue
                for j, lo, hi in lookup[other, order[y]]:
                    if explicit:
                        for b in range(lo, hi):
                            if joined or (a != b and (p if a // block == b // block else q)):
                                counts[i][j] += 1
                    elif joined:
                        counts[i][j] += hi - lo
                    else:
                        same = max(0, min(left + block, hi) - max(left, lo))
                        counts[i][j] += p * (same - int(lo <= a < hi)) + q * (hi - lo - same)

    root = lookup[source, 1][0][0]
    N = 2 * m * t
    if sum(sizes) != N or sizes[root] != 1:
        raise ArithmeticError("Incorrect vertex multiplicities")
    for i in timed(range(len(parts))):
        for j in range(i):
            if sizes[i] * counts[i][j] != sizes[j] * counts[j][i]:
                raise ArithmeticError("Undirected edge counts disagree")
    x = grounded_solve(counts, root, sizes)
    # x_v = N (G_uu - G_vu), G=L^+, because G has zero column sums.
    diag = sum(w * v for w, v in zip(sizes, x)) / (N * N)
    col = [diag - v / N for v in x]
    diag2 = sum(w * v * v for w, v in zip(sizes, col))
    return diag, diag2, sum(counts[root]), [
        (w, side, v) for w, (side, _, _), v in zip(sizes, parts, col)
    ]


def verify(m, R, T, S, shapes, candidate, ds, g1, g2):
    minimum = lcm(shapes[0][0], shapes[1][0])
    R, T, S = set(R), set(T), set(S)
    result = None
    for t in timed(sorted({minimum, 2 * minimum, candidate})):
        data = [direct_column(m, R, T, S, shapes, t, side, t <= 2 * minimum)
                for side in (0, 1)]
        for k, base in ((1, g1), (2, g2)):
            predicted = (base + correction(ds[0], shapes[0], t, k)
                         - correction(ds[1], shapes[1], t, k))
            observed = data[0][k - 1] - data[1][k - 1]
            if observed * t**(k + 1) != predicted:
                raise ArithmeticError("Spectral formula disagrees with Kirchhoff solution")
        deg = [item[2] for item in data]
        if deg != [degree(d, sh, t) for d, sh in zip(ds, shapes)]:
            raise ArithmeticError("Degrees disagree with direct counts")
        if t != candidate:
            continue
        sums, squares = [], []
        for u in (0, 1):
            s1 = s2 = F(0)
            for w, v, guv in data[u][3]:
                resistance = data[u][0] + data[v][0] - 2 * guv
                if resistance < 0:
                    raise ArithmeticError("Negative effective resistance")
                s1 += w * resistance
                s2 += w * resistance * resistance
            sums.append(s1)
            squares.append(s2)
        if (sums[0] != sums[1] or deg[0] == deg[1]
                or (deg[0] - deg[1]) * (squares[0] - squares[1]) > 0):
            raise ArithmeticError("Candidate fails the direct conjecture test")
        result = dict(degrees=deg, resistance_sum=str(sums[0]), S2=list(map(str, squares)))
    return result


def search():
    global completed, last, DEADLINE, verifying
    for m in timed(MODULI):
        rims, spokes, spec, weights = base_data(m)
        for R, T in timed(combinations_with_replacement(rims, 2)):
            for S in timed(spokes):
                info = base_modes(R, T, S, spec, weights)
                if info is None:
                    continue
                da, db, modes = info
                g1 = base_difference(modes, m, 1)
                g2 = None
                sa, la = lines(da)
                sb, lb = lines(db)
                unit = lcm(lcm(sa, sb), g1.denominator)
                A = [(int(g1 * unit) + a * (unit // sa), b * (unit // sa))
                     for a, b in la]
                B = [(a * (unit // sb), b * (unit // sb)) for a, b in lb]
                for i, (a, b) in timed(enumerate(A)):
                    for j, (c, e) in enumerate(B):
                        sh = (SHAPES[i], SHAPES[j])
                        multiple = lcm(sh[0][0], sh[1][0])
                        # Resistance sums are constant iff diag(L^+) is constant:
                        # sum_x r(u,x) = N G_uu + tr(G).
                        t = None
                        if b != e:
                            root, rem = divmod(c - a, b - e)
                            if rem == 0 and root > 0 and root % multiple == 0:
                                t = root
                        elif a == c:
                            # Identical slopes mean identical densities. Both
                            # the degree difference and the scaled second-moment
                            # difference are then independent of t.
                            t = multiple

                        key = (m, R, T, S, sh[0], sh[1])
                        if t is not None:
                            dd = degree(da, sh[0], t) - degree(db, sh[1], t)
                            if dd:
                                if g2 is None:
                                    g2 = base_difference(modes, m, 2)
                                diff = (g2 + correction(da, sh[0], t, 2)
                                        - correction(db, sh[1], t, 2))
                                # Under RR, S2(u) = 4(N G_uu^2 + (G^2)_uu).
                                if dd * diff <= 0:
                                    verifying = (key, t)
                                    DEADLINE = START + 875
                                    stats = verify(m, R, T, S, sh, t, (da, db), g1, g2)
                                    completed += 1
                                    last = key
                                    return dict(
                                        family="Cyclic two-layer clone graph",
                                        m=m, t=t, R=R, T=T, S=S, shapes=sh,
                                        rule="Vertices (i,x,a), i=0,1; x mod m; 0<=a<t. "
                                             "For distinct base positions join all clones iff the "
                                             "additive order of the coordinate difference lies in "
                                             "R (both layer 0), T (both layer 1), or S (cross-layer). "
                                             "At one base position with shape (h,p,q), distinct "
                                             "clones are adjacent with flag p in the same consecutive "
                                             "group of size t/h and flag q in different groups.",
                                        representatives=[[0, 0, 0], [1, 0, 0]], **stats)
                        completed += 1
                        last = key
    return None


def main():
    try:
        witness = search()
        status = "counterexample" if witness is not None else "none_found"
        note = ("Grounded Kirchhoff solves verified the witness and checked the formulas "
                "on the two smallest clone scales." if witness is not None else
                "No counterexample occurs in the covered construction families.")
    except Deadline:
        witness = None
        if verifying is None:
            status, note = "none_found", "The search deadline ended the reported prefix."
        else:
            status, note = "error", f"Independent verification timed out at {verifying}."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc} (candidate: {verifying})."
    checked = (
        f"{completed} connected pencils in enumeration order through inclusive key "
        f"(m,R,T,S,shapeA,shapeB)={last}; m schedule={MODULI}; R<=T in tuple order. "
        "Rims are empty, individual nonidentity order classes, punctured subgroups, "
        "and their complements among nonidentity elements; for m<=60 also pairs of "
        "classes and their complements. Spokes are all subgroups and the union of "
        "the identity with the order-m class. Jump tuples are sorted additive orders; "
        f"rim pairs then spokes are lexicographic, then shapes in product order from {SHAPES}. "
        "Each pencil covers every positive t divisible by both group counts."
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
