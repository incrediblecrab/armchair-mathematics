```python
import time

DEADLINE = time.monotonic() + 875
import sys
sys.dont_write_bytecode = True

import itertools
import json
import math
import random
from fractions import Fraction


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


# Suppress all degree-two vertices. Since the cycle rank is at least three,
# the result is a nonempty multigraph of minimum degree three. Its loops
# and parallel edges must NOT be discarded. A thread length below counts
# internal vertices, not edges.
def degree_sequences(k, excess, ceiling):
    tick()
    if not k:
        if not excess:
            yield ()
        return
    for x in range(min(ceiling, excess - k + 1), 0, -1):
        tick()
        if excess - x <= (k - 1) * x:
            for tail in degree_sequences(k - 1, excess - x, x):
                tick()
                yield (2 + x,) + tail


def canonical(a, deg, lengths=None):
    # First minimize the lower triangle of multiplicities in degree order.
    # Then minimize thread lengths under automorphisms of that SAME core.
    k = len(a)
    perm = []

    def smaller(used, less):
        tick()
        i = len(perm)
        if i == k:
            return less
        original = tuple(a[i][:i + 1])
        for u in range(k):
            tick()
            if used >> u & 1 or deg[u] != deg[i]:
                continue
            row = tuple(a[u][v] for v in perm) + (a[u][u],)
            if lengths is None:
                if row < original:
                    return True
                if row > original:
                    continue
                new_less = False
            else:
                if row != original:
                    continue
                new_less = less
                if not less:
                    w = tuple(lengths[u][v] for v in perm) + (lengths[u][u],)
                    ref = tuple(lengths[i][:i + 1])
                    if w > ref:
                        continue
                    new_less = w < ref
            perm.append(u)
            bad = smaller(used | (1 << u), new_less)
            perm.pop()
            if bad:
                return True
        return False

    return not smaller(0, False)


def cores(deg, budget):
    k = len(deg)
    pairs = [(i, j) for i in range(k) for j in range(i, k)]
    a = [[0] * k for _ in deg]
    left = list(deg)

    def visit(t, room):
        tick()
        if t == len(pairs):
            if not any(left) and canonical(a, deg):
                yield a
            return
        i, j = pairs[t]
        step = 2 if i == j else 1
        hi = min(left[i] // step, left[j])
        for c in range(hi + 1):
            tick()
            if j == k - 1 and c * step != left[i]:
                continue
            cost = 2 * c if i == j else max(0, c - 1)
            if cost > room:
                continue
            left[i] -= c
            left[j] -= c
            a[i][j] = a[j][i] = c
            yield from visit(t + 1, room - cost)
            left[i] += c
            left[j] += c
        a[i][j] = a[j][i] = 0

    yield from visit(0, budget)


def expansions(n, deg, a, want_adjacent):
    k = len(deg)
    slots = [(i, j) for i in range(k) for j in range(i, k)
             for _ in range(a[i][j])]
    lens = []

    def visit(t, left):
        tick()
        if t == len(slots):
            if left or any(x >= 2 for x in lens) != want_adjacent:
                return
            w = [[() for _ in deg] for _ in deg]
            for (i, j), x in zip(slots, lens):
                w[i][j] += (x,)
                w[j][i] = w[i][j]
            if not canonical(a, deg, w):
                return
            edges = []
            fresh = k
            for (i, j), x in zip(slots, lens):
                tick()
                path = [i] + list(range(fresh, fresh + x)) + [j]
                fresh += x
                edges.extend((min(u, v), max(u, v))
                             for u, v in zip(path, path[1:]))
            yield tuple(sorted(edges))
            return
        i, j = slots[t]
        lo = 2 if i == j else 0
        if t and slots[t] == slots[t - 1]:
            lo = max(lo, 1, lens[-1])
        for x in range(left, lo - 1, -1):
            tick()
            lens.append(x)
            yield from visit(t + 1, left - x)
            lens.pop()

    yield from visit(0, n - k)


def in_domain(n, edges):
    if (n < 1 or len(set(edges)) != len(edges)
            or any(not 0 <= u < v < n for u, v in edges)
            or len(edges) - n + 1 < 3 or (n == 4 and len(edges) == 6)):
        return False
    for omit in range(-1, len(edges)):
        tick()
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if i != omit:
                adj[u].append(v)
                adj[v].append(u)
        seen = {0}
        stack = [0]
        while stack:
            tick()
            for v in adj[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            return False
    return True


def cases(n, r):
    # Sum of (core degree - 2) is 2r-2. Long threads get priority.
    excess = 2 * r - 2
    for adjacent in (True, False):
        for k in range(min(n, excess), 0, -1):
            tick()
            if adjacent and n - k < 2:
                continue
            for deg in degree_sequences(k, excess, excess):
                tick()
                for a in cores(deg, n - k):
                    tick()
                    for edges in expansions(n, deg, a, adjacent):
                        tick()
                        if in_domain(n, edges):
                            yield edges


def words(n):
    # Strict reading: repetitions are allowed, order is immaterial, and the
    # empty product occurs once. The same generic f is used at every vertex.
    return [w for d in range(4)
            for w in itertools.combinations_with_replacement(range(n), d)]


def prediction(n, edges, deg):
    return (math.comb(n + 2, 3) - deg.count(2)
            - sum(deg[u] == deg[v] == 2 for u, v in edges)
            - int(max(deg) == 3))


# Normalize a2 to 1: the edge rescaling x -> a2*x and rescaling each
# generator by a2 identify the problem with parameters b_i=a_i/a2^(i-1),
# i>=3. These are still algebraically independent. Orientation is immaterial
# by the separate sign-change automorphisms of the square-zero variables.
def power_table(delta, point):
    f = (0, 1, 1) + tuple(point)
    prev = [1] + [0] * delta
    out = [prev]
    for _ in range(3):
        tick()
        prev = [sum(prev[d - i] * f[i] for i in range(1, d + 1))
                for d in range(delta + 1)]
        out.append([math.factorial(d) * v for d, v in enumerate(prev)])
    return out


class Matrix:
    def __init__(self, n, edges):
        self.edges = edges
        self.n = n
        self.inc = [0] * n
        self.neg = [0] * n
        for i, (u, v) in enumerate(edges):
            self.inc[u] |= 1 << i
            self.inc[v] |= 1 << i
            self.neg[v] |= 1 << i
        self.deg = [x.bit_count() for x in self.inc]
        self.delta = max(self.deg)
        self.w = words(n)
        self.plans = []
        self.cover = []
        self.bounds = []
        for w in self.w:
            tick()
            vs = tuple(dict.fromkeys(w))
            mult = tuple(w.count(v) for v in vs)
            used = 0
            initial = []
            for v in vs:
                initial.append(self.inc[v] & ~used)
                used |= self.inc[v]
            self.cover.append(used)
            self.bounds.append(tuple(
                sum(min(q, max(0, self.deg[v] - q) // (i - 1))
                    for v, q in zip(vs, mult))
                for i in range(3, self.delta + 1)))
            shared = [(1 << h, vs.index(u), vs.index(v))
                      for h, (u, v) in enumerate(edges) if u in vs and v in vs]
            plans = []
            # At most three internally shared edges. Assign an absent edge
            # to its default owner only, so no assignment is double-counted.
            for switches in range(1 << len(shared)):
                tick()
                owners = initial[:]
                req = 0
                for h, (bit, src, dst) in enumerate(shared):
                    if switches >> h & 1:
                        owners[src] ^= bit
                        owners[dst] |= bit
                        req |= bit
                neg = sum(mask & self.neg[v] for mask, v in zip(owners, vs))
                plans.append((req, neg, tuple(zip(mult, owners))))
            self.plans.append(plans)

    def packed(self):
        starts, cover, req, neg = [], [], [], []
        qlist, masks = [], []
        for u, plans in zip(self.cover, self.plans):
            tick()
            starts.append(len(req))
            for r, s, parts in plans:
                pp = parts + ((0, 0),) * (3 - len(parts))
                cover.append(u)
                req.append(r)
                neg.append(s)
                qlist.append([q for q, _ in pp])
                masks.append([m for _, m in pp])
        return (starts, np.array(cover), np.array(req), np.array(neg),
                np.array(qlist).T, np.array(masks).T)

    def blocks(self, packed, point, p):
        starts, cover, req, neg, qs, masks = packed
        table = np.array(power_table(self.delta, point), dtype=np.int64) % p
        lut = np.array([i.bit_count() for i in range(256)], dtype=np.int16)

        def pc(x):
            # All search layers have at most 13 edges.
            return lut[x & 255] + lut[x >> 8]

        stop = 1 << len(self.edges)
        for base in range(0, stop, 96):
            tick()
            s = np.arange(base, min(base + 96, stop), dtype=np.int64)[:, None]
            ok = ((s & ~cover) == 0) & ((s & req) == req)
            val = ok * (1 - 2 * (pc(s & neg) & 1))
            for q, mask in zip(qs, masks):
                val = val * table[q, pc(s & mask)]
            yield base, np.add.reduceat(val, starts, axis=1) % p


def modular(M, packed, p, point, target):
    # A nonzero minor here is a characteristic-zero generic lower bound.
    # Only a fixed slab of square-free rows and O(number_of_words^2)
    # pivot storage are kept. All ndarray arithmetic is integer arithmetic:
    # even 220*(10007-1)^2 fits easily in int64.
    width = len(M.w)
    piv, samples = [], []
    R = np.empty((0, width), dtype=np.int64)
    for base, A in M.blocks(packed, point, p):
        tick()
        if piv:
            A = (A - A[:, piv] @ R) % p
        ids = list(range(base, base + len(A)))
        new = []
        old = set(piv)
        h = 0
        for j in range(width):
            tick()
            if j in old:
                continue
            nz = np.flatnonzero(A[h:, j])
            if not nz.size:
                continue
            z = h + int(nz[0])
            if z != h:
                A[[h, z]] = A[[z, h]]
                ids[h], ids[z] = ids[z], ids[h]
            row = A[h] * pow(int(A[h, j]), -1, p) % p
            A = (A - A[:, j:j + 1] * row) % p
            A[h] = row
            new.append(j)
            h += 1
            if len(piv) + h == target:
                return None
            if h == len(A):
                break
        if h:
            if piv:
                R = (R - R[:, new] @ A[:h]) % p
            R = np.vstack((R, A[:h]))
            piv.extend(new)
            samples.extend(ids[:h])
    return piv, samples, R, point


def planned_entry(plans, mask, tab):
    total = 0
    for req, neg, parts in plans:
        if mask & req != req:
            continue
        val = -1 if (mask & neg).bit_count() & 1 else 1
        for q, own in parts:
            val *= tab[q][(mask & own).bit_count()]
        total += val
    return total


def exact_rows(M, cols, point, masks):
    tab = power_table(M.delta, point)
    cc = [(M.cover[j], M.plans[j]) for j in cols]
    for s in masks:
        tick()
        yield [0 if s & ~u else planned_entry(pl, s, tab) for u, pl in cc]


def direct_rows(M, cols, point, masks):
    # Independent verifier. Do not use ownership plans, combined powers,
    # incidence masks from the search, or its modular coefficient matrices.
    # Multiply the individual factors in the quotient: choose disjoint,
    # nonempty subsets whose union is the requested square-free monomial.
    inc = [0] * M.n
    minus = [0] * M.n
    for h, (a, b) in enumerate(M.edges):
        inc[a] += 1 << h
        inc[b] += 1 << h
        minus[b] += 1 << h
    f = (0, 1, 1) + tuple(point)
    g = [math.factorial(i) * v for i, v in enumerate(f)]
    data = []
    alphabetical = words(M.n)
    for j in cols:
        tick()
        w = alphabetical[j]
        suffix = [0] * (len(w) + 1)
        for h in range(len(w) - 1, -1, -1):
            suffix[h] = suffix[h + 1] | inc[w[h]]
        data.append((w, suffix))

    def coefficient(w, suffix, h, s):
        tick()
        if s & ~suffix[h] or s.bit_count() < len(w) - h:
            return 0
        if h == len(w):
            return int(s == 0)
        v = w[h]
        needed = s & ~suffix[h + 1]
        optional = s & inc[v] & ~needed
        sub = optional
        total = 0
        while True:
            tick()
            take = needed | sub
            if take:
                k = take.bit_count()
                value = g[k]
                if (take & minus[v]).bit_count() & 1:
                    value = -value
                if value:
                    total += value * coefficient(w, suffix, h + 1, s ^ take)
            if not sub:
                break
            sub = (sub - 1) & optional
        return total

    for s in masks:
        tick()
        yield [coefficient(w, suffix, 0, s) for w, suffix in data]


def primitive(row):
    d = math.gcd(*row)
    return [v // d for v in row] if d > 1 else row


def integer_full(rows, size):
    piv = {}
    for row in rows:
        tick()
        for j in range(size):
            tick()
            x = row[j]
            if not x:
                continue
            if j not in piv:
                piv[j] = primitive(row[j:])
                break
            v = piv[j]
            d = math.gcd(v[0], x)
            a, b = v[0] // d, x // d
            row[j:] = primitive([a * y - b * z for y, z in zip(row[j:], v)])
        if len(piv) == size:
            return True
    return False


def rational_full(rows, size):
    # Separate elimination for independent verification.
    basis = {}
    for row in rows:
        tick()
        v = {i: x for i, x in enumerate(row) if x}
        while v:
            tick()
            j = max(v)
            c = v[j]
            if j not in basis:
                basis[j] = {i: Fraction(x, c) for i, x in v.items()}
                break
            for i, x in basis[j].items():
                y = v.get(i, 0) - c * x
                if y:
                    v[i] = y
                else:
                    v.pop(i, None)
        if len(basis) == size:
            return True
    return False


def submasks(cover):
    s = 0
    while True:
        tick()
        yield s
        if s == cover:
            return
        s = (s - cover) & cover


def grid(bounds, i=0, prefix=()):
    tick()
    if i == len(bounds):
        yield prefix
    else:
        for x in range(1, bounds[i] + 2):
            tick()
            yield from grid(bounds, i + 1, prefix + (x,))


def generic_full(M, cols, direct=False, preferred=None, samples=None):
    # Deterministic identity test, not a probabilistic inference of rank
    # deficiency. In each maximal minor the separate variable degrees are
    # bounded by sums of the column bounds. A grid with one more point in
    # each coordinate detects every nonzero such minor.
    if not cols:
        return True
    if direct:
        rows, full = direct_rows, rational_full
        cover = (1 << len(M.edges)) - 1
        # Independently bound degrees: a factor at v can use b_i only if
        # deg(v)>=i, and contributes at most one copy.
        deg = [sum(v in e for e in M.edges) for v in range(M.n)]
        w = words(M.n)
        bounds = [sum(deg[v] >= i for j in cols for v in w[j])
                  for i in range(3, max(deg) + 1)]
    else:
        rows, full = exact_rows, integer_full
        cover = 0
        for j in cols:
            cover |= M.cover[j]
        # With q repeated factors, t copies of b_i require at least
        # q + t*(i-1) incident edges at that vertex.
        bounds = [sum(M.bounds[j][h] for j in cols)
                  for h in range(M.delta - 2)]
    if preferred is not None:
        if full(rows(M, cols, preferred, samples), len(cols)):
            return True
    for point in grid(bounds):
        tick()
        if full(rows(M, cols, point, submasks(cover)), len(cols)):
            return True
    return False


def exact_basis(M, end, info):
    piv, _, R, _ = info
    basis = [j for j in piv if j < end]
    original = set(basis)
    dependencies = {}
    for j in range(end):
        tick()
        if j in original:
            continue
        # The specialized RREF only suggests a short circuit. Test that
        # circuit generically; accidental modular zeros are harmless.
        hint = [c for i, c in enumerate(piv) if c < end and R[i, j]]
        if not generic_full(M, hint + [j]):
            dependencies[j] = hint
        elif len(hint) != len(basis) and not generic_full(M, basis + [j]):
            dependencies[j] = basis[:]
        else:
            basis.append(j)
    return basis, dependencies


def verify(M, two, three, info):
    n, edges = M.n, M.edges
    # Recheck the hypotheses directly on the claimed labeled simple graph.
    if (not all(0 <= u < v < n for u, v in edges)
            or len(set(edges)) != len(edges) or len(edges) < n + 2
            or (n == 4 and len(edges) == 6)):
        raise ArithmeticError("witness outside graph domain")
    for omit in range(-1, len(edges)):
        tick()
        parts = [{v} for v in range(n)]
        for h, (u, v) in enumerate(edges):
            if h == omit:
                continue
            a = next(s for s in parts if u in s)
            b = next(s for s in parts if v in s)
            if a is not b:
                parts.remove(b)
                a.update(b)
        if len(parts) != 1:
            raise ArithmeticError("witness disconnected or has a bridge")

    ranks = []
    for d, (basis, deps) in ((2, two), (3, three)):
        tick()
        end = math.comb(n + d, d)
        B = set(basis)
        if (len(B) != len(basis) or B & deps.keys()
                or B | deps.keys() != set(range(end))):
            raise ArithmeticError("incomplete column certificate")
        if not generic_full(M, basis, True, info[3], info[1]):
            raise ArithmeticError("unverified independent columns")
        for j, support in deps.items():
            tick()
            if (not set(support) <= B or len(set(support)) != len(support)
                    or generic_full(M, support + [j], True)):
                raise ArithmeticError("unverified column dependence")
        ranks.append(len(B))
    deg = [sum(i == u or i == v for u, v in edges) for i in range(n)]
    twos = {i for i, d in enumerate(deg) if d == 2}
    rhs = (n * (n + 1) * (n + 2) // 6 - len(twos)
           - sum(u in twos and v in twos for u, v in edges) - (max(deg) == 3))
    if ranks[1] - ranks[0] == rhs:
        raise ArithmeticError("candidate satisfies the conjecture")
    return {"n": n, "edges": edges, "dim_F2": ranks[0],
            "dim_F3": ranks[1], "predicted_difference": rhs}


def investigate(n, edges):
    global phase
    M = Matrix(n, edges)
    end2 = math.comb(n + 2, 2)
    rhs = prediction(n, edges, M.deg)

    # Generic UPPER bound on the increment:
    # Y_v^3=0 at degree two. For adjacent degree-two u,v,
    # Y_u^2 Y_v + Y_u Y_v^2=0: only the three-edge term survives,
    # with opposite signs at their shared edge. At Delta=3 invert f:
    # sum_v [Y_v-a2 Y_v^2+(2a2^2-a3)Y_v^3]=sum_v X_v=0.
    # Its cubic part has a nonzero pure cube at a degree-three vertex.
    # These formal cubic relations are independent (distinct pure cubes,
    # distinct mixed pairs, then the degree-three vertex). Thus diff<=rhs.
    # Since dim F2<=end2, reaching end2+rhs proves BOTH generic ranks.
    target = end2 + rhs
    packed = M.packed()
    best = None
    for p in (1009, 10007):
        tick()
        rng = random.Random(20261130 + p)
        point = tuple(rng.randrange(2, p) for _ in range(M.delta - 2))
        info = modular(M, packed, p, point, target)
        if info is None:
            return None
        if best is None or len(info[0]) > len(best[0]):
            best = info

    phase = "exact resolution of a specialization shortfall"
    two = exact_basis(M, end2, best)
    three = exact_basis(M, len(M.w), best)
    if len(three[0]) - len(two[0]) == rhs:
        return None
    phase = "independent verification"
    return verify(M, two, three, best)


def main():
    global np, phase
    progress = []
    witness = None
    status = "none_found"
    note = "Every graph in the indicated range satisfies the generic equality."
    phase = "initialization"
    try:
        import numpy as np
        # Cheapest edge algebras first; at equal edge count use fewer columns.
        layers = sorted(((n + r - 1, n, r) for n in (8, 9)
                         for r in (3, 4, 5)))
        for _, n, r in layers:
            tick()
            rec = [n, r, 0, False]
            progress.append(rec)
            phase = "graph enumeration"
            for edges in cases(n, r):
                tick()
                phase = "generic rank certification"
                found = investigate(n, edges)
                rec[2] += 1
                if found is not None:
                    witness = found
                    status = "counterexample"
                    note = "Independent square-free multiplication verified both generic ranks."
                    break
                phase = "graph enumeration"
            if witness is not None:
                break
            rec[3] = True
    except TimeUp:
        note = "The wall-time guard stopped " + phase + " without counting an unfinished case."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"{phase} failed with {type(exc).__name__}: {str(exc)[:240]}."
    checked = "; ".join(
        f"n={n}, |E|-n+1={r}: "
        + (f"all {count} classes" if complete
           else f"first {count} classes in this script's cases({n},{r}) order")
        for n, r, count, complete in progress
    ) or "No graph completed"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
