```python
import time

START = time.monotonic()
DEADLINE = START + 845  # Reserve time for independent verification and output.

import json
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd


N = 8
FULL = (1 << N) - 1
BASE = tuple((15 ^ (1 << i)) | (1 << (i + 4)) for i in range(4)) + (240,)


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def watched(iterable):
    for item in iterable:
        tick()
        yield item


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def additions():
    yield ()
    for a in watched(range(1, FULL + 1)):
        yield (a,)
    for a in watched(range(1, FULL + 1)):
        for b in watched(range(a + 1, FULL + 1)):
            yield (a, b)


def representative(extra):
    # A redundant addition disappears on minimization, even if a different
    # addition also removes the base member that made it redundant.
    if any((s & a) == s for a in extra for s in BASE):
        return False
    if len(extra) == 2 and (extra[0] & extra[1]) in extra:
        return False
    if extra:
        for p in watched(permutations(range(4))):
            image = []
            for a in extra:
                low = sum(((a >> i) & 1) << p[i] for i in range(4))
                high = sum(((a >> (i + 4)) & 1) << (p[i] + 4) for i in range(4))
                image.append(low | high)
            if tuple(sorted(image)) < extra:
                return False
    return True


def weights(j):
    w = [1] * N
    if j:
        w[(j - 1) % N] = 0 if j <= N else 2
    return w


def cover_data(C):
    best = [N + 2] * (2 * N + 1)
    union = [0] * len(best)
    first = [0] * len(best)
    # Strictly ALL covers: a nonminimal cover can matter at weight zero.
    for mask in watched(range(FULL + 1)):
        if not all(mask & s for s in C):
            continue
        size = bin(mask).count("1")
        for j in range(len(best)):
            cost = size
            if j and mask & (1 << ((j - 1) % N)):
                cost += -1 if j <= N else 1
            if cost < best[j]:
                best[j], union[j], first[j] = cost, mask, mask
            elif cost == best[j]:
                union[j] |= mask
    return best, union, first


def kernel_line(rows, n):
    """Primitive integer kernel vector for n-1 independent rows, else None."""
    a = [list(row) for row in rows]
    piv = []
    for j in watched(range(n)):
        k = len(piv)
        if k == len(a):
            break
        h = next((i for i in range(k, len(a)) if a[i][j]), None)
        if h is None:
            continue
        a[k], a[h] = a[h], a[k]
        p = a[k][j]
        for i in range(k + 1, len(a)):
            t = a[i][j]
            if t:
                g = gcd(p, t)
                u, v = p // g, t // g
                a[i] = [u * x - v * y for x, y in zip(a[i], a[k])]
        piv.append(j)
    if len(piv) != n - 1:
        return None
    x = [0] * n
    x[next(j for j in range(n) if j not in piv)] = 1
    for i in reversed(range(len(piv))):
        j = piv[i]
        p, t = a[i][j], -dot(a[i], x)
        g = gcd(p, t)
        x = [z * (p // g) for z in x]
        x[j] = t // g
    return x


def smith_obstruction(A, b):
    """Smith reduction; carry the left unimodular transformation on the right."""
    nr, nc = len(A), len(A[0])
    M = [list(row) + [int(i == j) for j in range(nr)]
         for i, row in enumerate(A)]

    def swap_cols(j, k):
        for row in M:
            row[j], row[k] = row[k], row[j]

    diag = []
    for k in watched(range(min(nr, nc))):
        pos = min(((abs(M[i][j]), i, j)
                   for i in range(k, nr) for j in range(k, nc) if M[i][j]),
                  default=None)
        if pos is None:
            break
        _, i, j = pos
        M[k], M[i] = M[i], M[k]
        swap_cols(k, j)
        while True:
            tick()
            restart = False
            for i in range(k + 1, nr):
                if M[i][k]:
                    q = M[i][k] // M[k][k]
                    M[i] = [x - q * y for x, y in zip(M[i], M[k])]
                    if M[i][k]:
                        M[i], M[k] = M[k], M[i]
                        restart = True
                        break
            if restart:
                continue
            for j in range(k + 1, nc):
                if M[k][j]:
                    q = M[k][j] // M[k][k]
                    for row in M:
                        row[j] -= q * row[k]
                    if M[k][j]:
                        swap_cols(j, k)
                        restart = True
                        break
            if restart:
                continue
            bad = next((i for i in range(k + 1, nr)
                        if any(M[i][j] % M[k][k] for j in range(k + 1, nc))),
                       None)
            if bad is None:
                break
            M[k] = [x + y for x, y in zip(M[k], M[bad])]
        if M[k][k] < 0:
            M[k] = [-x for x in M[k]]
        diag.append(M[k][k])

    for i in range(len(diag), nr):
        if dot(M[i][nc:], b):
            raise ArithmeticError("inconsistent affine hull of a nonempty face")
    for i, d in enumerate(diag):
        odd = d // (d & -d)
        t = M[i][nc:]
        h = dot(t, b)
        if h % odd:
            return {"nonzero_smith_diagonal": diag, "index_zero_based": i,
                    "row_multiplier": t, "transformed_rhs": h,
                    "odd_modulus": odd}
    return None


def obstructed_face(C, w, B, cost):
    # A matching dual value is necessary for ANY optimal integral vertex:
    # every integral vertex is a minimal-cover indicator. By weak/strong
    # duality, equality with the minimum cover cost is also sufficient for
    # primal optimality of every minimum cover.
    if cost == 0:
        return None  # The zero packing attains the upper bound.
    m = len(C)
    inc = [[(s >> i) & 1 for s in C] for i in range(N)]
    zero_weight = sum(1 << i for i in range(N) if not w[i])
    groups = tuple(i for i in range(N) if B & (1 << i) and w[i])
    allowed = []
    for j, s in enumerate(C):
        t = s & B
        if t and not (t & (t - 1)) and not (s & zero_weight):
            allowed.append(j)

    # Equality with cover B forces positive columns to meet B exactly once,
    # and each positive-weight row of B to be saturated. On a given positive
    # support these group rows are disjoint and independent. Extend them to
    # a basis of tight capacity rows: this streams every optimal vertex.
    common_cap, common_zero = FULL, (1 << m) - 1
    seen = False
    for p in watched(range(len(groups), min(N, len(allowed)) + 1)):
        for J in watched(combinations(allowed, p)):
            sub = [[row[j] for j in J] for row in inc]
            if any(not any(sub[i]) for i in groups):
                continue
            other = [i for i in range(N) if not B & (1 << i) and any(sub[i])]
            for T in watched(combinations(other, p - len(groups))):
                z = kernel_line([sub[i] + [-w[i]] for i in groups + T], p + 1)
                if z is None or not z[-1]:
                    continue
                if z[-1] < 0:
                    z = [-u for u in z]
                nums, den = z[:-1], z[-1]
                if min(nums) <= 0:
                    continue
                loads = [dot(row, nums) for row in sub]
                if any(h > den * wi for h, wi in zip(loads, w)):
                    continue
                if not den & (den - 1):
                    return None  # Explicit feasible dyadic optimum.
                seen = True
                common_zero &= ~sum(1 << j for j in J)
                common_cap &= sum(1 << i for i in range(N)
                                  if loads[i] == den * w[i])
    if not seen:
        return None

    # The dual polytope is bounded (each member is nonempty). Thus tightness
    # at all optimal vertices is tightness everywhere on the optimal face.
    A, b = [[1] * m], [cost]
    for i in range(N):
        if common_cap & (1 << i):
            A.append(inc[i])
            b.append(w[i])
    for j in range(m):
        if common_zero & (1 << j):
            A.append([int(h == j) for h in range(m)])
            b.append(0)
    cert = smith_obstruction(A, b)
    # No odd obstruction means the hull has a dyadic point. Translates of
    # dyadic combinations of an integer basis of real kernel directions
    # are dense in the hull, hence meet the relative interior of the face.
    return (A, b, cert) if cert is not None else None


def integral_star(C, B):
    v = [(B >> i) & 1 for i in range(N)]
    rows = [[int(i == j) for j in range(N)] for i in range(N)]
    rows += [[(s >> j) & 1 for j in range(N)] for s in C]
    slack = [dot(row, v) - int(i >= N) for i, row in enumerate(rows)]
    active = [i for i, h in enumerate(slack) if h == 0]

    # Enumerate the entire edge star, not just the optimal face. At a vertex
    # the tangent cone is pointed; its rays have N-1 independent tight rows.
    for I in watched(combinations(active, N - 1)):
        d = kernel_line([rows[i] for i in I], N)
        if d is None:
            continue
        slope = [dot(row, d) for row in rows]
        if any(slope[i] < 0 for i in active):
            if any(slope[i] > 0 for i in active):
                continue
            slope = [-t for t in slope]  # Reverse d; divisibility is unchanged.
        step = min((Fraction(h, -t) for h, t in zip(slack, slope) if t < 0),
                   default=None)
        # Strict reading: an unbounded edge has no second vertex.
        if step is not None and any((step.numerator * x) % step.denominator
                                    for x in d):
            return False
    return True


def candidate(C, w, first, cost):
    hull = obstructed_face(C, w, first, cost)
    if hull is None:
        return None
    # Integer vertices are precisely the indicators of minimal covers:
    # each chosen element needs a private tight row, and these rows together
    # with the zero coordinates have full rank.
    for B in watched(range(1, FULL + 1)):
        if sum(w[i] for i in range(N) if B & (1 << i)) != cost:
            continue
        if not all(s & B for s in C):
            continue
        if any(not any((s & B) == (1 << i) for s in C)
               for i in range(N) if B & (1 << i)):
            continue
        if integral_star(C, B):
            return B, hull
    return None


# Independent verifier: Fraction Gauss-Jordan on the original inequalities,
# without the search's support reduction, tangent rays, or kernel solver.
def qrref(rows, n):
    a = [[Fraction(x) for x in row] for row in rows]
    r = 0
    for j in watched(range(n)):
        h = next((i for i in range(r, len(a)) if a[i][j]), None)
        if h is None:
            continue
        a[r], a[h] = a[h], a[r]
        pivot = a[r][j]
        a[r] = [x / pivot for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][j]:
                t = a[i][j]
                a[i] = [x - t * y for x, y in zip(a[i], a[r])]
        r += 1
    return r, a


def qvertices(inequalities, n):
    # Each row represents a*x >= b. Degenerate bases may repeat a vertex;
    # every consumer is insensitive to repetition, so no catalogue is needed.
    for basis in watched(combinations(inequalities, n)):
        r, a = qrref([row + [b] for row, b in basis], n)
        if r == n:
            x = tuple(row[-1] for row in a)
            slacks = [dot(row, x) - b for row, b in inequalities]
            if min(slacks) >= 0:
                yield x, [i for i, h in enumerate(slacks) if not h]


def require(condition, message):
    if not condition:
        raise ArithmeticError("verification failed: " + message)


def verify(C, w, B, hull):
    E = tuple(range(1, N + 1))
    require(all(0 < s <= FULL for s in C), "invalid member mask")
    edges = [frozenset(e for e in E if s & (1 << (e - 1))) for s in C]
    require(edges and all(edges) and len(set(edges)) == len(edges)
            and not any(s < t for s in edges for t in edges), "not a clutter")
    require(len(w) == N and all(type(h) is int and h >= 0 for h in w),
            "invalid weights")

    best, covered = None, set()
    for k in watched(range(N + 1)):
        for subset in watched(combinations(E, k)):
            if any(s.isdisjoint(subset) for s in edges):
                continue
            h = sum(w[e - 1] for e in subset)
            if best is None or h < best:
                best, covered = h, set(subset)
            elif h == best:
                covered.update(subset)
    require(covered == set(E), "minimum covers miss an element")

    v = tuple(int(bool(B & (1 << (e - 1)))) for e in E)
    cost = dot(w, v)
    require(cost == best, "wrong corner cost")
    P = [([int(e == f) for e in E], 0) for f in E]
    P += [([int(e in s) for e in E], 1) for s in edges]
    require(all(dot(row, v) >= b for row, b in P), "infeasible corner")
    tight = {i for i, (row, b) in enumerate(P) if dot(row, v) == b}
    require(qrref([P[i][0] for i in tight], N)[0] == N, "not a vertex")

    neighbors = set()  # Witness output only; capped at 256 distinct indicators.
    for x, active in qvertices(P, N):
        require(dot(w, x) >= cost, "better primal vertex")
        if x == v:
            continue
        common = [P[i][0] for i in active if i in tight]
        # At the midpoint, exactly the common rows are tight. Their rank
        # gives the codimension of the smallest face containing both points.
        if len(common) >= N - 1 and qrref(common, N)[0] == N - 1:
            require(all(t.denominator == 1 and t in (0, 1) for t in x),
                    "nonintegral or non-indicator neighbor")
            neighbors.add(tuple(int(t) for t in x))
            require(len(neighbors) <= 256, "neighbor output bound exceeded")

    m = len(edges)
    cap = [[int(e in s) for s in edges] for e in E]
    unit = [[int(i == j) for j in range(m)] for i in range(m)]
    D = [(row, 0) for row in unit]
    D += [([-t for t in row], -h) for row, h in zip(cap, w)]
    always, packing = set(range(len(D))), None
    for y, active in qvertices(D, m):
        value = sum(y)
        require(value <= cost, "dual value exceeds cover cost")
        if value == cost:
            always.intersection_update(active)
            if packing is None:
                packing = [str(t) for t in y]
    require(packing is not None, "no matching dual optimum")
    A2, b2 = [[1] * m], [cost]
    for i in range(N):
        if m + i in always:
            A2.append(cap[i])
            b2.append(w[i])
    for j in range(m):
        if j in always:
            A2.append(unit[j])
            b2.append(0)
    A, b, cert = hull
    require(A == A2 and b == b2, "incorrect optimal affine hull")

    # Direct modular proof, independent of trusting the Smith algorithm:
    # odd modulus divides t*A but not t*b; clearing a power of two cannot help.
    t, odd = cert["row_multiplier"], cert["odd_modulus"]
    require(len(t) == len(A2) and odd > 1 and odd % 2 == 1, "invalid multiplier")
    lhs = [sum(t[i] * A2[i][j] for i in range(len(t))) for j in range(m)]
    h = dot(t, b2)
    d = 0
    for a in lhs:
        d = gcd(d, a)
    require(d == cert["nonzero_smith_diagonal"][cert["index_zero_based"]] and
            all(a % odd == 0 for a in lhs) and h == cert["transformed_rhs"]
            and h % odd != 0, "invalid Smith obstruction")
    return {"E": list(E), "C": [sorted(s) for s in edges], "w": w, "v": v,
            "neighbors": sorted(neighbors), "optimum": cost,
            "one_optimal_packing_in_C_order": packing,
            "optimal_affine_hull_in_C_order": {"A": A2, "b": b2},
            "smith_obstruction": cert}


def search():
    global DEADLINE
    count, last = 0, None

    def result(status, witness, note):
        checked = (
            "E=1..8; base members ({1,2,3,4} minus {i}) union {i+4} "
            "for i=1..4, and {5,6,7,8}. Completed prefix of %d cases, "
            "last inclusive (extra masks, weight index)=%s. Order: 0,1,2 "
            "extras, then lexicographic increasing mask tuple (bit 0=element 1), "
            "then weight index 0..16. Omit additions containing a base member "
            "or another addition; keep the lexicographically least tuple under "
            "simultaneous permutations of the two blocks of four. Minimize the "
            "resulting family by inclusion. Index 0 is all ones; indices 1..8 "
            "zero that element; indices 9..16 double element index-8."
            % (count, last if last is not None else "none")
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # No binary, active-variable, or small-corner-complexity restriction.
        for extra in watched(additions()):
            if not representative(extra):
                continue
            family = BASE + extra
            C = tuple(sorted(s for s in family
                             if not any(t != s and (t & s) == t for t in family)))
            best, union, first = cover_data(C)
            for j in watched(range(2 * N + 1)):
                witness = None
                if union[j] == FULL:
                    w = weights(j)
                    hit = candidate(C, w, first[j], best[j])
                    if hit is not None:
                        DEADLINE = START + 880
                        witness = verify(C, w, *hit)
                count += 1
                last = (extra, j)
                if witness is not None:
                    return result("counterexample", witness,
                                  "Independent verification confirms the corner and the odd-modulus obstruction.")
        return result("none_found", None,
                      "The specified zero-, one-, and two-addition search was exhausted up to the stated equivalences.")
    except TimeLimit:
        return result("none_found", None,
                      "The wall-time cutoff was reached and any unfinished case is excluded from the prefix.")
    except Exception as exc:
        return result("error", None, "Search stopped on %s: %s." %
                      (type(exc).__name__, str(exc).rstrip(".")))


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
