```python
import time

START = time.monotonic()

import sys
sys.dont_write_bytecode = True

import json
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd

SEARCH_END = START + 720
HARD_END = START + 880
deadline = SEARCH_END

# Resource limits cause a case to be left unchecked, never declared compatible.
MAX_AMBIENT = 1600
MAX_RANK = 384
MAX_ENTRIES = 60000          # per echelon basis
MAX_BITS = 768
TAG = 1 << 48               # ordinary search coordinates use at most 7*6 bits


class Timeout(Exception):
    pass


class Cap(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise Timeout()


def partitions(n, largest):
    tick()
    if not n:
        yield ()
    else:
        for a in range(min(n, largest), 0, -1):
            tick()
            for tail in partitions(n - a, a):
                tick()
                yield (a,) + tail


def eligible(lam, p, q):
    return (sum(a * (a - 1) // 2 for a in lam) >= p and
            sum(b * a for b, a in enumerate(lam)) >= q)


def primitive(v):
    if not v:
        return v
    g = 0
    for a in v.values():
        tick()
        g = gcd(g, a)
        if g == 1:
            break
    if v[min(v)] < 0:
        g = -g
    if g != 1:
        w = {}
        for j, a in v.items():
            tick()
            w[j] = a // g
        v = w
    for a in v.values():
        tick()
        if a.bit_length() > MAX_BITS:
            raise Cap()
    return v


def eliminate(v, b, j):
    g = gcd(v[j], b[j])
    s, t = b[j] // g, v[j] // g
    if s == 1:
        w = v.copy()
    else:
        w = {}
        for k, a in v.items():
            tick()
            w[k] = s * a
    for k, a in b.items():
        tick()
        z = w.get(k, 0) - t * a
        if z:
            w[k] = z
        else:
            w.pop(k, None)
    return primitive(w)


class Space:
    # Stored rows are immutable after insertion; copies may share them.
    def __init__(self, other=None):
        self.rows = {} if other is None else other.rows.copy()
        self.weight = 0 if other is None else other.weight

    def __len__(self):
        return len(self.rows)

    def rest(self, v):
        while v:
            tick()
            j = min(v)
            b = self.rows.get(j)
            if b is None:
                break
            v = eliminate(v, b, j)
        return v

    def add(self, v):
        v = self.rest(v)
        if not v:
            return False
        if len(self) >= MAX_RANK or self.weight + len(v) > MAX_ENTRIES:
            raise Cap()
        self.rows[min(v)] = primitive(v)
        self.weight += len(v)
        return True

    def extend(self, other):
        for v in other.rows.values():
            tick()
            self.add(v)


def contained(a, b):
    if a is b:
        return True
    if len(a) > len(b):
        return False
    for v in a.rows.values():
        tick()
        if b.rest(v):
            return False
    return True


def intersection(a, b):
    if a is b:
        return a
    if len(a) > len(b):
        a, b = b, a
    if not a:
        return a
    # Eliminate (v,v), v in a, against (w,0), w in b. Zero first
    # components give precisely the intersection in the tagged coordinates.
    aug, out = Space(b), Space()
    for v in a.rows.values():
        tick()
        w = v.copy()
        for j, t in v.items():
            tick()
            w[TAG + j] = t
        w = aug.rest(w)
        if w and min(w) >= TAG:
            u = {}
            for j, t in w.items():
                tick()
                u[j - TAG] = t
            out.add(u)
        elif w:
            aug.add(w)
    return a if len(out) == len(a) else out


def derivative_orders(cells, p, q):
    # Assign the remaining powers to columns, not to labels. Every nonzero
    # derivative has a surviving determinant term and is therefore obtained
    # this way, up to simultaneous permutation of the variable labels.
    n = len(cells)
    sx, sy = [0] * (n + 1), [0] * (n + 1)
    for i in reversed(range(n)):
        sx[i] = sx[i + 1] + cells[i][0]
        sy[i] = sy[i + 1] + cells[i][1]
    d = [0] * n

    def walk(i, x, y):
        tick()
        if i == n:
            if x == y == 0:
                yield tuple(sorted(d, reverse=True))
            return
        a, b = cells[i]
        for u in range(max(0, x - sx[i + 1]), min(a, x) + 1):
            for v in range(max(0, y - sy[i + 1]), min(b, y) + 1):
                tick()
                d[i] = (a - u) | ((b - v) << 3)
                yield from walk(i + 1, x - u, y - v)

    yield from walk(0, p, q)


def seed(cells, d):
    # In the divided-power monomial basis every surviving coefficient is
    # the column-permutation sign times the SAME nonzero product of factorials.
    # A row's remaining exponents and d uniquely determine that permutation.
    choices = []
    for z in d:
        dx, dy = z & 7, z >> 3
        choices.append([(j, (a - dx) | ((b - dy) << 3))
                        for j, (a, b) in enumerate(cells)
                        if a >= dx and b >= dy])
    row = {}

    def walk(i, used, key, sign):
        tick()
        if i == len(d):
            if len(row) >= 512:
                raise Cap()
            row[key] = sign
            return
        for j, power in choices[i]:
            tick()
            bit = 1 << j
            if not used & bit:
                odd = (used >> (j + 1)).bit_count() & 1
                walk(i + 1, used | bit, key | (power << (6 * i)),
                     -sign if odd else sign)

    walk(0, 0, 0, 1)
    return row


def swap_key(key, i):
    s = 6 * i
    diff = ((key >> s) ^ (key >> (s + 6))) & 63
    return key ^ (diff << s) ^ (diff << (s + 6))


@lru_cache(maxsize=2048)
def orbit_coordinate(n, key):
    flips = ties = 0
    for h in range(n // 2):
        s = 12 * h
        a, b = (key >> s) & 63, (key >> (s + 6)) & 63
        if a == b:
            ties |= 1 << h
        elif a > b:
            flips |= 1 << h
            key = swap_key(key, 2 * h)
    return key, flips, ties


def components(lam, p, q):
    cells = tuple((a, b) for b, width in enumerate(lam) for a in range(width))
    n = len(cells)
    full = Space()
    blocks = [Space() for _ in range(n // 2 + 1)]
    seen = set()
    for d in derivative_orders(cells, p, q):
        tick()
        if d in seen:
            continue
        if len(seen) == 256:
            seen.clear()
        seen.add(d)
        v = seed(cells, d)
        if not full.add(v):
            continue
        todo = [v]
        while todo:
            tick()
            v = todo.pop()
            folded = [{} for _ in blocks]
            for key, c in v.items():
                tick()
                j, flips, ties = orbit_coordinate(n, key)
                for k, row in enumerate(folded):
                    mask = (1 << k) - 1
                    if ties & mask:
                        continue
                    a = -c if (flips & mask).bit_count() & 1 else c
                    z = row.get(j, 0) + a
                    if z:
                        row[j] = z
                    else:
                        row.pop(j, None)
            for block, row in zip(blocks, folded):
                tick()
                block.add(row)
            # Close the span under adjacent transpositions. Only independent
            # original vectors need to be queued, not their whole orbit.
            for i in range(n - 1):
                tick()
                w = {}
                for j, c in v.items():
                    tick()
                    w[swap_key(j, i)] = c
                if full.add(w):
                    todo.append(w)
    return blocks


def obstruction(labelled):
    # All D_lam are invariant under label permutations. The disjoint swaps
    # (1 2),(3 4),... split every lattice expression into character spaces:
    # their signed averaging projectors commute with sums AND intersections
    # of invariant spaces. Folding monomials gives coordinates on one such
    # image (one signed coordinate per surviving orbit). Conjugating the
    # pairs shows that only the number k of negative signs matters.
    names, spaces = [], []
    for name, a in labelled:
        tick()
        if not a:
            continue
        duplicate = False
        for b in spaces:
            tick()
            if len(a) == len(b) and contained(a, b):
                duplicate = True
                break
        if not duplicate:
            names.append(name)
            spaces.append(a)
    m = len(spaces)
    if m < 3:
        return None

    supers = []
    for a in spaces:
        mask = 0
        for j, b in enumerate(spaces):
            tick()
            if contained(a, b):
                mask |= 1 << j
        supers.append(mask)

    @lru_cache(maxsize=24)
    def meet(mask):
        tick()
        bit = mask & -mask
        a = spaces[bit.bit_length() - 1]
        other = mask ^ bit
        return intersection(a, meet(other)) if other else a

    def labels(mask):
        return [names[i] for i in range(m) if mask & (1 << i)]

    # Descending binary order on nonempty masks. Before S, the sum of all
    # previous meets is H = sum_j E_Tj, where j runs over missing bits and
    # Tj consists of j and the higher set bits of S (first differing bit).
    # In a common basis E_S intersect H must be R = sum_j E_(S union {j}).
    # Conversely, if every check passes, extending R to E_S adds independent
    # vectors modulo H. Induction gives a common basis: the selected vectors
    # from supersets of S span E_S. Thus this tests the entire generated
    # lattice, not just triples of original generators.
    allbits = (1 << m) - 1
    try:
        for s in range(allbits, 0, -1):
            tick()
            missing = allbits ^ s
            if missing.bit_count() < 2:
                continue
            if any((s & (1 << i)) and (supers[i] & missing)
                   for i in range(m)):
                continue  # R already equals E_S.
            a = meet(s)
            if not a:
                continue
            r = Space()
            terms = []
            for j in range(m):
                tick()
                bit = 1 << j
                if missing & bit:
                    r.extend(meet(s | bit))
                    if len(r) == len(a):
                        break
                    terms.append((s & -(bit << 1)) | bit)
            if len(r) == len(a):
                continue
            h = Space()
            for t in terms:
                tick()
                h.extend(meet(t))
            joined = Space(h)
            joined.extend(a)
            if len(a) + len(h) - len(joined) > len(r):
                return labels(s), [labels(t) for t in terms]
        return None
    finally:
        meet.cache_clear()


# Independent verifier: ordinary monomials, labelled differential operators,
# Leibniz expansion with falling factorials, Fraction elimination, and
# annihilators for intersections. No search echelon rows, ranks, or derivative
# seeds are trusted.
def bounded_fraction(a):
    if max(a.numerator.bit_length(), a.denominator.bit_length()) > 1024:
        raise Cap()
    return a


class QSpace:
    def __init__(self, other=None):
        self.rows = {} if other is None else other.rows.copy()
        self.weight = 0 if other is None else other.weight

    def put(self, row):
        v = row.copy()
        while v:
            tick()
            i = max(v)
            c = v[i]
            b = self.rows.get(i)
            if b is None:
                if self.weight + len(v) > MAX_ENTRIES:
                    raise Cap()
                for j in v:
                    tick()
                    v[j] = bounded_fraction(Fraction(v[j], c))
                self.rows[i] = v
                self.weight += len(v)
                return
            for j, t in b.items():
                tick()
                u = bounded_fraction(v.get(j, 0) - c * t)
                if u:
                    v[j] = u
                else:
                    v.pop(j, None)


def qsum(bases):
    out = QSpace()
    for b in bases:
        tick()
        if not out.rows:
            out = QSpace(b)
        else:
            for v in b.rows.values():
                tick()
                out.put(v)
    return out


def perp(b, dimension):
    # Pivots are the largest indices. Assign free variables one at a time
    # and solve the homogeneous equations in increasing pivot order.
    pivots = sorted(b.rows)
    out = QSpace()
    for free in range(dimension):
        tick()
        if free in b.rows:
            continue
        x = {free: Fraction(1)}
        for i in pivots:
            tick()
            t = 0
            for j, c in b.rows[i].items():
                tick()
                if j in x:
                    t = bounded_fraction(t - c * x[j])
            if t:
                x[i] = t
        out.put(x)
    return out


def direct_space(n, p, q, k, lam, coordinates):
    if (len(lam) == 0 or sum(lam) != n or min(lam) <= 0 or
            tuple(sorted(lam, reverse=True)) != lam):
        raise ValueError("invalid verification partition")
    diagram = tuple((a, b) for b in range(len(lam)) for a in range(lam[b]))
    dx = sum(a for a, b in diagram) - p
    dy = sum(b for a, b in diagram) - q
    mx, my = lam[0] - 1, len(lam) - 1
    fac = [factorial(i) for i in range(n + 1)]
    powers = [None] * n
    orders = [None] * n
    result = QSpace()

    def term(i, columns, coefficient, row):
        tick()
        if not columns:
            canonical = list(powers)
            for h in range(n // 2):
                j = 2 * h
                a, b = canonical[j:j + 2]
                if a == b and h < k:
                    return
                if a > b:
                    canonical[j], canonical[j + 1] = b, a
                    if h < k:
                        coefficient = -coefficient
            key = tuple(canonical)
            idx = coordinates.setdefault(key, len(coordinates))
            if len(coordinates) > MAX_AMBIENT:
                raise Cap()
            c = row.get(idx, 0) + coefficient
            if c:
                row[idx] = c
            else:
                row.pop(idx, None)
            return
        u, v = orders[i]
        for j, (a, b) in enumerate(columns):
            tick()
            if a >= u and b >= v:
                powers[i] = a - u, b - v
                c = coefficient * (fac[a] // fac[a - u]) * (fac[b] // fac[b - v])
                term(i + 1, columns[:j] + columns[j + 1:],
                     -c if j % 2 else c, row)

    def operators(i, x, y):
        tick()
        left = n - i
        if not (0 <= x <= left * mx and 0 <= y <= left * my):
            return
        if not left:
            row = {}
            term(0, diagram, 1, row)
            result.put(row)
            return
        # A nonzero derivative order at a single label must itself be a
        # cell, since a partition diagram is downward closed. Include (0,0).
        for u, v in diagram:
            tick()
            if u <= x and v <= y:
                orders[i] = u, v
                operators(i + 1, x - u, y - v)

    operators(0, dx, dy)
    return result


def verify(n, p, q, k, a_names, terms):
    if not (n in (6, 7) and p >= 0 and q >= 0 and 0 <= k <= n // 2):
        raise ValueError("invalid verification domain")
    coordinates, primal = {}, {}
    for group in [a_names] + terms:
        tick()
        for lam in group:
            tick()
            if lam not in primal:
                primal[lam] = direct_space(n, p, q, k, lam, coordinates)
    dim = len(coordinates)
    dual = {}
    for lam, space in primal.items():
        tick()
        dual[lam] = perp(space, dim)
    primal.clear()

    def dual_meet(group):
        return qsum(dual[lam] for lam in group)

    ad = dual_meet(a_names)
    # Retain the first failed BINARY distribution step in the finite sum.
    b = QSpace()
    ab = QSpace()
    for i, group in enumerate(terms):
        tick()
        cd = dual_meet(group)
        c = perp(cd, dim)
        bc = qsum((b, c))
        left = perp(qsum((ad, perp(bc, dim))), dim)
        ac = perp(qsum((ad, cd)), dim)
        right = qsum((ab, ac))
        if len(left.rows) > len(right.rows):
            return {
                "N": n, "bidegree": [p, q],
                "A_intersection_of": a_names,
                "B_sum_of_intersections": terms[:i],
                "C_intersection_of": group,
                "character": {
                    "disjoint_transpositions_1_based":
                        [[2*h + 1, 2*h + 2] for h in range(n // 2)],
                    "signs": [-1 if h < k else 1 for h in range(n // 2)]
                },
                "dim_character_part_of_A_intersect_B_plus_C": len(left.rows),
                "dim_character_part_of_sum_of_intersections": len(right.rows)
            }
        b, ab = bc, left
    raise ArithmeticError("independent computation did not confirm the failure")


def main():
    global deadline
    completed = []
    witness = None
    status = "none_found"
    note = "No distributivity failure was found in the completed range."
    verifying = False
    try:
        jobs = []
        # Strict reading: a separate common basis for each fixed positive N,
        # all partitions of that same N, and arbitrary mixed derivatives
        # including order zero. Never combine spaces for different N.
        # Bigrading allows testing one bidegree at a time, extending a common
        # basis of the sum by any homogeneous complements. All matrices are
        # rational, so ranks, sums and intersections base-change exactly to C.
        for n in (6, 7):
            top = n * (n - 1) // 2
            for p in range(top + 1):
                for q in range(p + 1):
                    tick()
                    ambient = comb(n + p - 1, p) * comb(n + q - 1, q)
                    if ambient > MAX_AMBIENT or p == q == 0:
                        continue
                    count = sum(1 for lam in partitions(n, n) if eligible(lam, p, q))
                    if count >= 3:
                        jobs.append((ambient, count, n, p, q))
        # Ambient size first, then number of generators; no stored catalogue
        # of permutations, derivative operators, monomial products, or meets.
        jobs.sort()
        for _, _, n, p, q in jobs:
            deadline = SEARCH_END
            tick()
            deadline = min(SEARCH_END, time.monotonic() + 65)
            blocks = [[] for _ in range(n // 2 + 1)]
            try:
                for lam in partitions(n, n):
                    tick()
                    if eligible(lam, p, q):
                        for k, b in enumerate(components(lam, p, q)):
                            blocks[k].append((lam, b))
            except (Cap, Timeout):
                continue
            for k, labelled in enumerate(blocks):
                try:
                    tick()
                    failure = obstruction(labelled)
                except Cap:
                    continue
                except Timeout:
                    break
                if failure is None:
                    completed.append((n, p, q, k))
                else:
                    verifying = True
                    deadline = HARD_END
                    witness = verify(n, p, q, k, *failure)
                    status = "counterexample"
                    note = "Direct differentiation independently verifies a strict dimension gap in the indicated character space."
                    break
            if witness is not None:
                break
    except (Timeout, Cap):
        if verifying:
            status = "error"
            note = "A candidate exceeded the independent verification budget and is not reported as a counterexample."
    except Exception as exc:
        status = "error"
        note = "The exact computation stopped with " + type(exc).__name__ + ": " + str(exc)

    # At most polynomially many short progress records; reserve wall time
    # for formatting even if verification used its entire allowance.
    checked = (
        "For N=6,7, (0,0) and all nonnegative bidegrees with at most two "
        "partitions satisfying sum_cells a >= p and sum_cells b >= q are "
        "automatically compatible. Additional completed (N,p,q,k) tests "
        "(also (N,q,p,k) by diagram transposition), against all partitions "
        "and all lattice expressions in the sign block with k negative "
        "disjoint-pair swaps, including its conjugate blocks: "
        + json.dumps(completed, separators=(",", ":"))
        + ("; additionally the binary identity in the witness." if witness else ".")
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
