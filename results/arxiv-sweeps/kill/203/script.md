```python
import time

START = time.monotonic()
DEADLINE = START + 835  # Reserve time for independent verification and output.

import itertools
import json
import math
from collections import namedtuple
from fractions import Fraction
from functools import lru_cache


class Deadline(Exception):
    pass


class CaseLimit(Exception):
    pass


def clock():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pop(x):
    return x.bit_count() if hasattr(int, "bit_count") else bin(x).count("1")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


# Vertex v has coordinates ((v >> i) & 1), with coordinate 0 first.
# Use the least subset mask under exactly the specified cube symmetries.
@lru_cache(maxsize=8192)
def canonical(d, mask):
    N = 1 << d
    vertices = [v for v in range(N) if mask & (1 << v)]
    steps = tuple(1 << i for i in range(d))
    low = [sum(1 << v for v in range(N) if not v & h) for h in steps]
    for perm in itertools.permutations(steps):
        clock()
        t = 0
        for v in vertices:
            w = sum(p for h, p in zip(steps, perm) if v & h)
            t |= 1 << w
        if t < mask:
            return False
        for j in range(1, N):  # Gray-code walk through all translations
            clock()
            i = (j & -j).bit_length() - 1
            h, s = steps[i], low[i]
            t = ((t & s) << h) | ((t >> h) & s)
            if t < mask:
                return False
    return True


def keys(stop=None):
    for n in range(2, 17):  # Singletons are points, with xc = 0.
        for d in range(1, 5):
            clock()
            N = 1 << d
            if n > N:
                continue
            mask = (1 << n) - 1
            while mask < (1 << N):
                clock()
                key = (n, d, mask)
                if stop is not None and key > stop:
                    return
                if canonical(d, mask):
                    yield key
                h = mask & -mask
                t = mask + h
                mask = t | (((mask ^ t) // h) >> 2)


def axes_for(points, d):
    a = [[x - y for x, y in zip(v, points[0])] for v in points[1:]]
    piv = []
    for j in range(d):
        clock()
        k = len(piv)
        h = next((i for i in range(k, len(a)) if a[i][j]), None)
        if h is None:
            continue
        a[k], a[h] = a[h], a[k]
        for i in range(k + 1, len(a)):
            u, v = a[k][j], a[i][j]
            if v:
                a[i] = [u * x - v * y for x, y in zip(a[i], a[k])]
        piv.append(j)
    return tuple(piv)


def small_det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        (u, v), (x, y) = a
        return u * y - v * x
    (a, b, c), (d, e, f), (g, h, i) = a
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def facets(p):
    r = len(p[0])
    rows = set()
    for face in itertools.combinations(p, r):
        clock()
        base = face[0]
        dif = [tuple(x - y for x, y in zip(v, base)) for v in face[1:]]
        w = tuple((-1 if j & 1 else 1) *
                  small_det([v[:j] + v[j + 1:] for v in dif])
                  for j in range(r))
        if not any(w):
            continue
        c = -dot(w, base)
        s = [c + dot(w, v) for v in p]
        if min(s) < 0 < max(s):
            continue
        g = 0
        for x in w:
            g = math.gcd(g, x)
        if min(s) < 0:
            g = -g
        rows.add(tuple(x // g for x in (c,) + w))
    return tuple(sorted(rows))


def splittable(marks, S):
    # Can two vertices together meet every marked facet?
    for u, v in itertools.combinations(range(len(S[0])), 2):
        clock()
        if all(not S[i][u] or not S[i][v] for i, _ in marks):
            return True
    return False


def fooling(S):
    marks = [(i, u) for i, row in enumerate(S) for u, x in enumerate(row) if x]
    adj = []
    for i, u in marks:
        clock()
        bits = 0
        for h, (j, v) in enumerate(marks):
            clock()
            if S[i][v] == 0 or S[j][u] == 0:
                bits |= 1 << h
        adj.append(bits)
    upper = min(len(S), len(S[0]))
    best, split = (), False
    seeds = sorted(range(len(marks)), key=lambda t: -pop(adj[t]))
    for seed in seeds[:32]:
        clock()
        chosen, avail = [marks[seed]], adj[seed]
        while avail:
            clock()
            todo, score, pick = avail, -1, None
            while todo:
                clock()
                b = todo & -todo
                j = b.bit_length() - 1
                val = pop(avail & adj[j])
                if val > score:
                    score, pick = val, j
                todo ^= b
            chosen.append(marks[pick])
            avail &= adj[pick]
        if len(chosen) > len(best) or (len(chosen) == len(best) and not split):
            best = tuple(chosen)
            split = splittable(best, S)
        if len(best) == upper and split:
            break
    return best, split


Hull = namedtuple("Hull", "d V axes H S cols act marks split lb ub order")


@lru_cache(maxsize=192)
def hull(key):
    n, d, mask = key
    V = tuple(tuple((v >> j) & 1 for j in range(d))
              for v in range(1 << d) if mask & (1 << v))
    axes = axes_for(V, d)
    p = tuple(tuple(v[j] for j in axes) for v in V)
    H = facets(p)
    S = tuple(tuple(row[0] + dot(row[1:], v) for v in p) for row in H)
    cols = tuple(zip(*S))
    act = tuple(sum(1 << i for i, x in enumerate(c) if x) for c in cols)
    marks, split = fooling(S)
    lb = max(len(axes) + 1, len(marks))
    ub = min(n, len(H))  # Vertex-simplex EF or the facets themselves.
    order = tuple(sorted(range(n), key=lambda u: (pop(act[u]), sum(cols[u]), u)))
    return Hull(d, V, axes, H, S, cols, act, marks, split, lb, ub, order)


def product_obstruction(A, B, target):
    # A fooling set is a set of positives no nonnegative rank-one summand
    # can cover two of. Within each factor its marks stay incompatible.
    # If two vertices x0,x1 meet all marked A facets, and y0,y1 do so in B,
    # append y1 to an A mark tight at x0, otherwise y0. Append x1 to a B
    # mark tight at y1, otherwise x0. Every cross pair now has a cross zero.
    if A.split and B.split and len(A.marks) + len(B.marks) >= target:
        return True

    # Try building a product fooling set directly. Finding a column subject
    # to specified zero rows separates into two scans, not a product table.
    m = len(A.H)
    ra = sorted(range(m), key=lambda i: sum(x > 0 for x in A.S[i]))
    rb = sorted(range(len(B.H)), key=lambda i: sum(x > 0 for x in B.S[i]))
    rb = [m + i for i in rb]
    mixed = []
    for i in range(max(len(ra), len(rb))):
        if i < len(ra):
            mixed.append(ra[i])
        if i < len(rb):
            mixed.append(rb[i])
    for order in (mixed, ra + rb, rb + ra, mixed[::-1]):
        clock()
        chosen = []
        for pos, i in enumerate(order):
            clock()
            if len(chosen) + len(order) - pos < target:
                break
            bit = 1 << i
            forbid = 0
            for b, support in chosen:
                if bit & support:
                    forbid |= b
            fa, fb = forbid & ((1 << m) - 1), forbid >> m
            u = next((u for u in A.order if not A.act[u] & fa
                      and (i >= m or A.act[u] & bit)), None)
            v = next((v for v in B.order if not B.act[v] & fb
                      and (i < m or B.act[v] & (bit >> m))), None)
            if u is not None and v is not None:
                chosen.append((bit, A.act[u] | (B.act[v] << m)))
                if len(chosen) >= target:
                    return True
    return False


def grid_search(A, B, k, scale):
    # S_product = U V, with primitive integral U columns and entries of V
    # in (1/scale) Z_+. This is a witness search, NOT a lower bound on real
    # nonnegative rank when it fails. No assumption of rational optimal EFs.
    left = 2400

    def step():
        nonlocal left
        clock()
        left -= 1
        if left < 0:
            raise CaseLimit

    def represented(D, c):
        if c in D:
            return True
        eligible = [g for g in D if all(x <= y for x, y in zip(g, c))]
        supp = [sum(1 << j for j, x in enumerate(g) if x) for g in eligible]
        tail = [0] * (len(supp) + 1)
        for i in range(len(supp) - 1, -1, -1):
            tail[i] = tail[i + 1] | supp[i]

        def fill(i, r):
            step()
            active = sum(1 << j for j, x in enumerate(r) if x)
            if not active:
                return True
            if active & ~tail[i]:
                return False
            g = eligible[i]
            limit = min(y // x for x, y in zip(g, r) if x)
            private = supp[i] & ~tail[i + 1]
            if private:
                j = (private & -private).bit_length() - 1
                h, rem = divmod(r[j], g[j])
                if rem or h > limit:
                    return False
                choices = (h,)
            else:
                choices = range(limit, -1, -1)
            for h in choices:
                step()
                if fill(i + 1, tuple(y - h * x for x, y in zip(g, r))):
                    return True
            return False

        return fill(0, c)

    def primitive(g):
        z = 0
        for x in g:
            z = math.gcd(z, x)
        return tuple(x // z for x in g) if z else None

    def candidates(c):
        m = len(A.H)
        fast = set()
        for v in (c[:m] + (0,) * (len(c) - m), (0,) * m + c[m:], c):
            g = primitive(v)
            if g is not None and g not in fast:
                fast.add(g)
                yield g
        active = [i for i, x in enumerate(c) if x]
        for i in active:
            step()
            g = tuple(int(j == i) for j in range(len(c)))
            if g not in fast:
                fast.add(g)
                yield g
        # Mixed-radix countdown; do not construct the Cartesian product.
        total = 1
        for i in active:
            total *= c[i] + 1
        for code in range(total - 1, 0, -1):
            step()
            t, gcd = code, 0
            v = [0] * len(c)
            for i in active:
                t, v[i] = divmod(t, c[i] + 1)
                gcd = math.gcd(gcd, v[i])
            if gcd == 1:
                g = tuple(v)
                if g not in fast:
                    yield g

    def extend(D, start):
        n = len(B.V)
        for t in range(start, len(A.V) * n):
            step()
            i, j = divmod(t, n)
            c = tuple(scale * x for x in A.cols[A.order[i]] + B.cols[B.order[j]])
            if represented(D, c):
                continue
            if len(D) == k:
                return None
            # Any successful extension needs a new generator <= this column
            # componentwise. Earlier representable columns stay representable.
            for g in candidates(c):
                step()
                if g not in D:
                    ans = extend(D + (g,), t)
                    if ans is not None:
                        return ans
            return None
        return D

    return extend((), 0)


def try_pair(A, B):
    target = A.lb + B.lb
    if len(A.V) == len(A.axes) + 1 or len(B.V) == len(B.axes) + 1:
        # Simplex factor with s >= 2 vertices: its s slack rows have disjoint
        # positive slices. Discard unused generators. Generators contributing
        # to these rows are private to their slice. If a slice uses only one,
        # its coefficient is positive throughout that slice, so its entire
        # other-factor block is zero (every facet is tight somewhere).
        # Restricting to that slice thus loses >= s generators for the other
        # factor. Otherwise restricting to any slice loses >= 2(s-1) >= s.
        return "equality", None
    if product_obstruction(A, B, target):
        exact = target == A.ub + B.ub
        return ("equality" if exact else "lower_target_excluded"), None
    for scale in (1, 2):
        clock()
        try:
            U = grid_search(A, B, target - 1, scale)
        except CaseLimit:
            if scale == 2:
                return "grid_capped", None
            continue
        if U is not None:
            return "refuted", U
    return "grid_exhausted", None


# Independent verification: reconstruct affine hulls and facet completeness,
# check the real-EF lower certificates, and check both inclusions for an
# explicit projected polyhedron. No search-side cone-membership routine used.
def rref(rows, nvars):
    a = [list(map(Fraction, row)) for row in rows]
    piv = []
    for j in range(nvars):
        clock()
        k = len(piv)
        h = next((i for i in range(k, len(a)) if a[i][j]), None)
        if h is None:
            continue
        a[k], a[h] = a[h], a[k]
        p = a[k][j]
        a[k] = [v / p for v in a[k]]
        for i in range(len(a)):
            clock()
            if i != k and a[i][j]:
                q = a[i][j]
                a[i] = [x - q * y for x, y in zip(a[i], a[k])]
        piv.append(j)
    return a, piv


def determinant(rows):
    a = [list(row) for row in rows]
    sign, prev = 1, 1
    for j in range(len(a) - 1):
        clock()
        h = next((i for i in range(j, len(a)) if a[i][j]), None)
        if h is None:
            return 0
        if h != j:
            a[h], a[j] = a[j], a[h]
            sign = -sign
        p = a[j][j]
        for i in range(j + 1, len(a)):
            for t in range(j + 1, len(a)):
                a[i][t] = (p * a[i][t] - a[i][j] * a[j][t]) // prev
        prev = p
    return sign * a[-1][-1]


def verify_factor(F):
    V, d, axes, H = F.V, F.d, F.axes, F.H
    require(type(d) is int and d > 0 and len(V) >= 2 and len(set(V)) == len(V),
            "invalid factor domain")
    for v in V:
        require(len(v) == d and all(type(x) is int and x in (0, 1) for x in v),
                "nonbinary vertex")
    r = len(axes)
    require(len(set(axes)) == r and all(0 <= j < d for j in axes), "bad axes")
    orig = [(1,) + v for v in V]
    P = [(1,) + tuple(v[j] for j in axes) for v in V]
    require(len(rref(orig, d + 1)[1]) == len(rref(P, r + 1)[1]) == r + 1,
            "projection not an affine isomorphism")
    require(r >= 1 and all(len(h) == r + 1 for h in H), "bad facet dimensions")
    S = [[sum(h[j] * p[j] for j in range(r + 1)) for p in P] for h in H]
    require(all(min(row) == 0 and max(row) > 0 for row in S), "invalid tight row")

    # Every facet of a full-dimensional r-polytope contains r affinely
    # independent vertices. A missing supporting plane gives one strict
    # determinant sign and no opposite sign.
    for ix in itertools.combinations(range(len(P)), r):
        clock()
        if any(all(row[i] == 0 for i in ix) for row in S):
            continue
        base = [P[i] for i in ix]
        signs = set()
        for p in P:
            clock()
            z = determinant(base + [p])
            if z:
                signs.add(z > 0)
            if len(signs) == 2:
                break
        require(len(signs) != 1, "missing facet")

    # For ANY real EF, choose a lift of each vertex. Affine Farkas applied
    # to a tight valid inequality expresses its slack as a nonnegative
    # combination of EF slacks (the constant remainder is zero by tightness).
    # Thus rank and fooling-set bounds apply even to unbounded extensions
    # with arbitrary real coefficients and free equations.
    if len(F.marks) == F.lb:
        for i, u in F.marks:
            require(0 <= i < len(S) and 0 <= u < len(V) and S[i][u] > 0,
                    "invalid fooling mark")
        for (i, u), (j, v) in itertools.combinations(F.marks, 2):
            clock()
            require(S[i][v] * S[j][u] == 0, "compatible fooling marks")
        cert = {"type": "fooling_set", "row_vertex_indices": F.marks}
    else:
        require(len(rref(S, len(V))[1]) >= F.lb, "false rank bound")
        cert = {"type": "ordinary_rank"}
    return S, {"d": d, "vertices": V, "axes": axes, "facet_rows": H,
               "xc_lower": F.lb, "lower_certificate": cert}


def verify_column(U, s):
    # This also defines V explicitly without storing a product-sized table:
    # first feasible independent basis, ordered by size then index tuple.
    eligible = [i for i, g in enumerate(U)
                if all(not x or y for x, y in zip(g, s))]
    for size in range(min(len(s), len(eligible)) + 1):
        for basis in itertools.combinations(eligible, size):
            clock()
            a, piv = rref(([U[i][j] for i in basis] + [y]
                           for j, y in enumerate(s)), size)
            if len(piv) != size or any(row[-1] for row in a[size:]):
                continue
            weights = [a[i][-1] for i in range(size)]
            if any(w < 0 for w in weights):
                continue
            for j, y in enumerate(s):
                clock()
                require(sum(U[i][j] * w for i, w in zip(basis, weights)) == y,
                        "incorrect reconstructed lift")
            return
    raise ValueError("unliftable product vertex")


def verify(A, B, U):
    SA, wa = verify_factor(A)
    SB, wb = verify_factor(B)
    require(len(U) < wa["xc_lower"] + wb["xc_lower"], "no strict saving")
    for g in U:
        require(len(g) == len(SA) + len(SB) and any(g)
                and all(type(x) is int and x >= 0 for x in g), "invalid generator")
    for u in range(len(A.V)):
        for v in range(len(B.V)):
            clock()
            s = [row[u] for row in SA] + [row[v] for row in SB]
            verify_column(U, s)
    # Uz >= 0 proves containment in the verified facet descriptions.
    # The verified lifts and convexity prove the reverse containment.
    return {
        "A": wa, "B": wb, "U_columns": U, "xc_product_upper": len(U),
        "indexing": "All indices are zero-based; facet rows are constant first.",
        "EF": ("In aff(A) x aff(B), set the stacked affine facet slacks "
               "(A first, using each factor's listed axes) equal to U*z, z>=0; "
               "project out z."),
        "V_columns": ("For each pair of listed vertices in A-major order let s be "
                      "its stacked slack. In increasing (size,index-tuple) order "
                      "take the first independent subset I of U columns for which "
                      "U_I*w=s has a nonnegative solution. Use that unique w on I "
                      "and zeros elsewhere.")
    }


def main():
    global DEADLINE
    # Strict domain: arbitrary nonempty binary vertex sets, including
    # lower-dimensional hulls; no full-dimensionality or distinct-factor
    # assumption. The four-dimensional cutoff is a search limit only.
    counts = dict.fromkeys(("equality", "lower_target_excluded", "grid_exhausted",
                            "grid_capped", "refuted"), 0)
    last = witness = None
    verifying = False
    status = "none_found"
    note = "Only equality-certified pairs are settled by an unsuccessful search."
    try:
        # Cheap vertex counts first; triangular traversal includes the diagonal.
        for hi in keys():
            clock()
            B = hull(hi)
            for lo in keys(hi):
                clock()
                A = hull(lo)
                outcome, U = try_pair(A, B)
                if U is not None:
                    verifying = True
                    DEADLINE = START + 888
                    witness = verify(A, B, U)
                    status = "counterexample"
                    note = "The verified product EF uses fewer inequalities than the sum of the certified real lower bounds."
                counts[outcome] += 1
                last = (hi, lo)
                if witness is not None:
                    break
            if witness is not None:
                break
    except Deadline:
        if verifying:
            status = "error"
            note = "Independent verification timed out so no candidate is reported."
        else:
            note = "The time cutoff stopped the search and inconclusive attempts are not real-rank exclusions."
    except Exception as exc:
        status, witness = "error", None
        note = "The search stopped on %s: %s." % (type(exc).__name__, str(exc))

    checked = (
        "Singleton factors skipped by xc(point)=0 and affine isomorphism. "
        "Otherwise 1<=d,e<=4, key=(vertex count,dimension,subset mask), bit v "
        "denotes vertex v with coordinate j=(v>>j)&1; least mask under coordinate "
        "permutations and flips. Completed attempts are exactly the lexicographic "
        "prefix of (hi,lo), lo<=hi, ending inclusively at %s (null=empty). "
        "Counts %s. lower_target_excluded rules out only the chosen lower-sum "
        "target; grid_exhausted exhausts integral generators with half-integral "
        "coefficients at that target; grid_capped is a partial search."
        % (json.dumps(last), json.dumps(counts, sort_keys=True))
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
