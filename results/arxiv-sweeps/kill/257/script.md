```python
import time

START = time.monotonic()
LIMIT = START + 810
HARD_LIMIT = START + 880

import json
from fractions import Fraction as Q
from functools import lru_cache


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= LIMIT:
        raise OutOfTime


def watch(xs):
    for x in xs:
        tick()
        yield x


memo = lru_cache
N = 8
MAX_LENGTH = 12

# Polynomials are in ascending degree; () is zero. No numerical fitting:
# interpolation below is over Q, with a proved degree bound.
def trim(p):
    p = list(p)
    while p and not p[-1]:
        tick()
        p.pop()
    return tuple(p)


def add(p, r, k=1, shift=0):
    if not r or not k:
        return p
    a = list(p) + [0] * max(0, len(r) + shift - len(p))
    for i, x in watch(enumerate(r)):
        a[i + shift] += k * x
    return trim(a)


def scale(p, k):
    return trim(k * x for x in watch(p))


def mul(p, r):
    a = ()
    for i, x in watch(enumerate(r)):
        a = add(a, p, x, i)
    return a


def value(p, q):
    a = 0
    for x in watch(reversed(p)):
        a = a * q + x
    return a


def interpolate(row):
    row = list(row)
    p, b, j = (), (1,), 0
    while row:
        tick()
        p = add(p, b, row[0])
        row = [y - x for x, y in watch(zip(row, row[1:]))]
        b = scale(mul(b, (-2 - j, 1)), Q(1, j + 1))
        j += 1
    return p


def ident(n):
    return tuple(range(1, n + 1))


def gens(g, n):
    return range(1 if g == "A" else 0, n)


def step(w, i, g):
    a = list(w)
    if i:
        a[i - 1], a[i] = a[i], a[i - 1]
    elif g == "B":
        a[0] = -a[0]
    else:
        a[0], a[1] = -a[1], -a[0]
    return tuple(a)


def down(w, i, g):
    if i:
        return w[i - 1] > w[i]
    return w[0] < 0 if g == "B" else w[0] + w[1] < 0


def last(g, w):
    return next((i for i in watch(gens(g, len(w))) if down(w, i, g)), None)


@memo(16384)
def word(g, w):
    s = last(g, w)
    return () if s is None else word(g, step(w, s, g)) + (s,)


def layer(g, n, length):
    # Queue-free breadth layers. The least right descent gives a unique parent.
    def visit(w, a):
        tick()
        if len(a) == length:
            yield w, a
            return
        for i in watch(gens(g, n)):
            if not down(w, i, g):
                v = step(w, i, g)
                if last(g, v) == i:
                    yield from visit(v, a + (i,))
    yield from visit(ident(n), ())


@memo(16384)
def below(g, v, w):
    for i in watch(reversed(word(g, w))):
        if down(v, i, g):
            v = step(v, i, g)
    return v == ident(len(v))


def interval(g, w):
    tick()
    s = last(g, w)
    if s is None:
        yield w
    else:
        for v in watch(interval(g, step(w, s, g))):
            if not down(v, s, g):
                yield v
                yield step(v, s, g)


@memo(16384)
def kl(g, v, w):
    tick()
    if not below(g, v, w):
        return ()
    d = len(word(g, w)) - len(word(g, v))
    if d <= 2:
        return (1,)
    s = last(g, w)
    x, vs = step(w, s, g), step(v, s, g)
    c = int(down(v, s, g))
    a = add(add((), kl(g, vs, x), 1, 1 - c), kl(g, v, x), 1, c)
    for z in watch(interval(g, x)):
        h = len(word(g, x)) - len(word(g, z))
        if h % 2 and down(z, s, g) and below(g, v, z):
            p = kl(g, z, x)
            if len(p) == (h + 1) // 2:
                a = add(a, kl(g, v, z), -p[-1], (h + 1) // 2)
    return a


def partitions(n, top=None):
    tick()
    if n == 0:
        yield ()
        return
    for i in watch(range(min(n, top if top is not None else n), 0, -1)):
        for t in watch(partitions(n - i, i)):
            yield (i,) + t


def irreps(g, n):
    for k in watch((n,) if g == "A" else range(n + 1)):
        for a in watch(partitions(k)):
            for b in watch(partitions(n - k)):
                if g == "D" and a < b:
                    continue
                for e in ((1, -1) if g == "D" and a == b else (0,)):
                    yield a, b, e


@memo(2048)
def symbol(g, n, label):
    a, b, e = label
    if g == "A" or e:
        return ("singleton", label), frozenset(), 1
    h = n + int(g == "B")
    top = {h - 1 - i + (a[i] if i < len(a) else 0) for i in watch(range(h))}
    bot = {n - 1 - i + (b[i] if i < len(b) else 0) for i in watch(range(n))}
    singles = tuple(sorted(top ^ bot, reverse=True))
    special = set(singles[::2])
    bits = frozenset((top - bot) ^ special)
    power = (len(singles) - (1 if g == "B" else 2)) // 2
    return (tuple(sorted(top & bot)), singles), bits, 1 << power


def pairing(g, n, i, j):
    f, a, d = symbol(g, n, i)
    h, b, _ = symbol(g, n, j)
    if f != h:
        return 0
    return Q(-1 if len(a & b) % 2 else 1, d)


def removals(a, b):
    for side, shape in enumerate((a, b)):
        for r, k in watch(enumerate(shape)):
            if r + 1 == len(shape) or shape[r + 1] < k:
                z = shape[:r] + ((k - 1,) if k > 1 else ()) + shape[r + 1:]
                yield (a if side else z), (z if side else b), (side, r, k - 1)


def tableaux(a, b):
    tick()
    if not a and not b:
        yield ()
    for x, y, box in watch(removals(a, b)):
        for t in watch(tableaux(x, y)):
            yield t + (box,)


def touched(g, path):
    return max((i + 1 if i else (2 if g == "D" else 1)
                for i in watch(path)), default=0)


@memo(8192)
def diagonal_trace(g, a, b, path, q, twist):
    tick()
    n = sum(a) + sum(b)
    if touched(g, path) < n:
        if twist:
            return 0
        return sum(diagonal_trace(g, x, y, path, q, False)
                   for x, y, _ in watch(removals(a, b)))
    charge = q if g == "B" else 1

    def walk(t, target, j):
        tick()
        if j == len(path):
            return int(t == target)
        i = path[j]
        if i == 0 and g == "B":
            return (-1 if t[0][0] else q) * walk(t, target, j + 1)
        k = (i or 1) - 1
        x, y = t[k:k + 2]
        if x[0] == y[0]:
            if x[1] == y[1]:
                return q * walk(t, target, j + 1)
            if x[2] == y[2]:
                return -walk(t, target, j + 1)
        rx = (-1 if x[0] else charge) * Q(q) ** (x[2] - x[1])
        ry = (-1 if y[0] else charge) * Q(q) ** (y[2] - y[1])
        d = (q - 1) * ry / (ry - rx)
        cross = -1 if i == 0 and x[0] != y[0] else 1
        u = t[:k] + (y, x) + t[k + 2:]
        return d * walk(t, target, j + 1) + cross * (1 + d) * walk(u, target, j + 1)

    ans = 0
    for t in watch(tableaux(a, b)):
        goal = tuple((1 - c, r, k) for c, r, k in t) if twist else t
        ans += walk(t, goal, 0)
    return ans


def local_trace(g, w, lab):
    a, b, e = lab
    L = len(word(g, w))
    row = [0] * (L + 1)
    for v in watch(interval(g, w)):
        p, path = kl(g, v, w), word(g, v)
        for j in watch(range(L + 1)):
            q = j + 2
            d = diagonal_trace(g, a, b, path, q, False)
            if e:
                d = (d + e * diagonal_trace(g, a, b, path, q, True)) * Q(1, 2)
            row[j] += value(p, q) * d
    return interpolate(row)


# Symmetric functions in complete homogeneous generators, with Q[u] scalars.
EMPTY = ((), ())
ONE = {EMPTY: (1,)}


def put(f, key, p):
    s = add(f.get(key, ()), p)
    if s:
        f[key] = s
    else:
        f.pop(key, None)


def join(a, b):
    return tuple(sorted(a + b, reverse=True))


def product(f, h):
    z = {}
    for (a, b), p in watch(f.items()):
        for (c, d), r in watch(h.items()):
            put(z, (join(a, c), join(b, d)), mul(p, r))
    return z


@memo(256)
def jt(a):
    # Stream the nonzero Jacobi-Trudi determinant terms.
    f = {}
    def rec(i, cols, part, s):
        tick()
        if i == len(a):
            k = tuple(sorted(part, reverse=True))
            f[k] = f.get(k, 0) + s
            return
        for j, c in watch(enumerate(cols)):
            h = a[i] - i + c
            if h >= 0:
                rec(i + 1, cols[:j] + cols[j + 1:], part + ((h,) if h else ()),
                    -s if j % 2 else s)
    rec(0, tuple(range(len(a))), (), 1)
    return {k: v for k, v in watch(f.items()) if v}


@memo(256)
def two_alphabets(a):
    f = ONE
    for h in watch(a):
        f = product(f, {(((i,) if i else ()), ((h-i,) if h-i else ())): (1,)
                        for i in watch(range(h + 1))})
    return f


@memo(1024)
def local(g, n, w):
    # Return an ordinary B-character lift and a split-class difference.
    # For A return induction to B and the even-cycle specialization instead.
    tick()
    ordinary, diff = {}, {}
    if all(down(w, i, g) for i in watch(gens(g, n))):
        # The unnormalized KL element of the longest element is sum T_v.
        if g == "A":
            degrees = range(2, n + 1)
        elif g == "B":
            degrees = range(2, 2 * n + 1, 2)
        else:
            degrees = (*range(2, 2 * n, 2), n)
        p = (1,)
        for d in watch(degrees):
            p = mul(p, (1,) * d)
        ordinary[((n,), ())] = p
    else:
        t = {i: local_trace(g, w, i) for i in watch(irreps(g, n))}
        for i in watch(t):
            p = ()
            for j, r in watch(t.items()):
                p = add(p, r, pairing(g, n, i, j))
            if not p:
                continue
            a, b, e = i
            if e:
                p = scale(p, Q(1, 2))
                for c, k in watch(jt(a).items()):
                    put(diff, (c, ()), scale(p, e * k))
            for c, k in watch(jt(a).items()):
                for d, h in watch(jt(b).items()):
                    put(ordinary, (c, d), scale(p, k * h))
    if g != "A":
        return ordinary, diff
    lift, half = {}, {}
    for (a, _), p in watch(ordinary.items()):
        for key, r in watch(two_alphabets(a).items()):
            put(lift, key, mul(p, r))
        if all(i % 2 == 0 for i in a):
            put(half, (tuple(i // 2 for i in a), ()), p)
    return lift, half


def support(g, path):
    used = set(path)
    cuts = [0] + [i for i in watch(range(1, N))
                  if i not in used and not (i == 1 and g == "D" and 0 in used)] + [N]
    factors = []
    for lo, hi in watch(zip(cuts, cuts[1:])):
        t = "A"
        if lo == 0 and 0 in used and (g == "B" or 1 in used):
            t = g
        n = hi - lo
        v = ident(n)
        for i in watch(path):
            if i == 0 and lo == 0:
                v = step(v, int(t == "A"), t)
            elif lo < i < hi:
                v = step(v, i - lo, t)
        factors.append((t, n, v))
    outer = -1 if g == "D" and 0 in used and 1 not in used else 1
    return tuple(sorted(factors)), outer


def expansion(g, factors, outer):
    # Geometric parabolic induction: the containing partial flag is x-stable;
    # over each such flag the fiber is the corresponding Levi variety.
    # This applies to IC, including for singular w. Monodromy induces from
    # the Levi Weyl group, not from its normalizer.
    f, d = ONE, ONE
    for t, n, v in watch(factors):
        lift, half = local(t, n, v)
        f = product(f, lift)
        if g == "D":
            d = product(d, half)
    if g == "B":
        return {(a, b, 0): p for (a, b), p in watch(f.items())}

    # On a split class with unsigned cycle lengths 2*rho the difference
    # H_{aa}^+ - H_{aa}^- is 2^len(rho) times H_a(rho), with opposite sign
    # on the outer conjugate. For an unsigned A-factor fixed coordinate-sign
    # choices cancel its 2 per cycle in this normalization. Its H_nu(2*rho)
    # is zero unless every part is even, and then equals H_{nu/2}(rho).
    # With no D-factor the B coset set splits into two D coset sets; on the
    # unsigned split class all fixed choices have even sign parity.
    k = 1 if any(t == "D" for t, _, _ in factors) else Q(1, 2)
    out = {}
    for (a, b), p in watch(f.items()):
        if a != b:
            put(out, (max(a, b), min(a, b), 0), scale(p, k))
        else:
            for e in (1, -1):
                put(out, (a, a, e), scale(p, k))
    for (a, _), p in watch(d.items()):
        for e in (1, -1):
            put(out, (a, a, e), scale(p, e * outer * k))
    return out


def bad(p):
    falling = False
    for j, x in watch(enumerate(p)):
        if x < 0 or x.denominator != 1:
            return True
        if j:
            if x > p[j-1] and falling:
                return True
            falling |= x < p[j-1]
    return False


@memo(4096)
def examine(g, factors, outer):
    f = expansion(g, factors, outer)
    return next((k for k, p in watch(f.items()) if bad(p)), None)


# Independent certificate check. Use the character identity specified in the
# question for the IH side, at full ambient rank, without factoring the index
# into Levi components. Reconstruct the other side by the defining action on
# ordered blocks, on EVERY conjugacy class, including both split classes.
# Equality at length(w)+1 distinct q's determines these degree <=length(w)
# polynomials. Verification does not use the search's KL recurrence,
# interpolation, Schur-to-h conversion, or parabolic induction.
def subwords(g, path):
    # One mask per element, selected by its right-greedy distinguished subword.
    for mask in watch(range(1 << len(path))):
        v = ident(N)
        for j, s in watch(enumerate(path)):
            if mask >> j & 1:
                v = step(v, s, g)
        u = v
        for j in watch(range(len(path) - 1, -1, -1)):
            move = down(u, path[j], g)
            if move != bool(mask >> j & 1):
                break
            if move:
                u = step(u, path[j], g)
        else:
            yield v


@memo(8192)
def rpoly(g, v, z):
    if v == z:
        return (1,)
    if len(word(g, v)) >= len(word(g, z)):
        return ()
    s = word(g, z)[-1]
    x, y = step(v, s, g), step(z, s, g)
    if down(v, s, g):
        return rpoly(g, x, y)
    p = rpoly(g, v, y)
    return add(add(scale(p, -1), p, 1, 1), rpoly(g, x, y), 1, 1)


@memo(8192)
def bar_kl(g, v, w):
    tick()
    if v == w:
        return (1,)
    d = len(word(g, w)) - len(word(g, v))
    s = ()
    for z in watch(subwords(g, word(g, w))):
        if len(word(g, z)) > len(word(g, v)):
            r = rpoly(g, v, z)
            if r:
                s = add(s, mul(r, bar_kl(g, z, w)), -1)
    return trim(s[:(d + 1) // 2])


@memo(8192)
def check_matrix_trace(g, a, b, path, q, swap):
    # Independently sum closed matrix paths, using the transposed off-diagonal
    # seminormal normalization q-d, and multiplying in reverse order.
    tick()
    n = sum(a) + sum(b)
    if n > touched(g, path):
        return 0 if swap else sum(check_matrix_trace(g, x, y, path, q, False)
                                  for x, y, _ in watch(removals(a, b)))
    total = 0
    for t in watch(tableaux(a, b)):
        dest = tuple((c ^ int(swap), i, j) for c, i, j in t)
        slots = list(t)

        def rec(j, weight):
            tick()
            if j < 0:
                return weight if tuple(slots) == dest else 0
            s = path[j]
            if g == "B" and s == 0:
                return rec(j-1, weight * (q if not slots[0][0] else -1))
            i = max(1, s)
            l, r = slots[i-1:i+1]
            if l[:2] == r[:2]:
                return rec(j-1, q * weight)
            if (l[0], l[2]) == (r[0], r[2]):
                return rec(j-1, -weight)
            ratio = Q(q) ** ((l[2]-l[1]) - (r[2]-r[1]))
            if l[0] != r[0]:
                ratio *= -(Q(q) ** (1 - 2*l[0]) if g == "B" else 1)
            diag = (q-1) / (1-ratio)
            ans = rec(j-1, diag * weight)
            slots[i-1], slots[i] = r, l
            ans += rec(j-1, weight * (q-diag) *
                       (-1 if s == 0 and l[0] != r[0] else 1))
            slots[i-1], slots[i] = l, r
            return ans
        total += rec(len(path)-1, 1)
    return total


def classes(g):
    # Encode a cyclically ordered list of SOURCE signs for each cycle.
    for k in watch(range(N + 1)):
        for a in watch(partitions(k)):
            for b in watch(partitions(N-k)):
                if g == "D" and len(b) % 2:
                    continue
                cyc = tuple((1,) * i for i in a) + tuple((-1,) + (1,)*(i-1) for i in b)
                yield cyc
                if g == "D" and not b and all(i % 2 == 0 for i in a):
                    yield ((-1,) + (1,)*(a[0]-2) + (-1,),) + cyc[1:]


def sign(signs):
    return -1 if signs.count(-1) % 2 else 1


def block_character(label, cyc):
    a, b, e = label

    @memo(512)
    def fixed(j, caps, flip):
        tick()
        if j == len(cyc):
            return int(not any(caps))
        c = cyc[j]
        if flip and len(c) % 2:
            return 0
        size = len(c) // (2 if flip else 1)
        result = 0
        for i, space in watch(enumerate(caps)):
            if space >= size:
                f = (sign(c[::2]) + sign(c[1::2]) if flip else
                     (sign(c) if i >= len(a) else 1))
                if f:
                    rest = caps[:i] + (space-size,) + caps[i+1:]
                    result += f * fixed(j+1, rest, flip)
        return result

    try:
        v = fixed(0, a+b, False)
        return v if not e else Q(v + e * fixed(0, a, True), 2)
    finally:
        fixed.cache_clear()


@memo(2048)
def symmetric_character(a, cycles):
    # Murnaghan-Nakayama by bead moves.
    tick()
    if sum(a) != sum(cycles):
        return 0
    if not cycles:
        return 1
    beads = [x + len(a)-1-i for i, x in enumerate(a)]
    answer = 0
    for j, x in watch(enumerate(beads)):
        y = x-cycles[0]
        if y >= 0 and y not in beads:
            s = sum(y < h < x for h in beads)
            h = sorted(beads[:j] + [y] + beads[j+1:], reverse=True)
            p = tuple(z for i, b in enumerate(h) if (z := b-len(h)+1+i))
            answer += (-1)**s * symmetric_character(p, cycles[1:])
    return answer


def ordinary_character(lab, cyc):
    a, b, e = lab
    v = 0
    for mask in watch(range(1 << len(cyc))):
        plus, minus, k = [], [], 1
        for j, c in watch(enumerate(cyc)):
            if mask >> j & 1:
                minus.append(len(c))
                k *= sign(c)
            else:
                plus.append(len(c))
        if sum(plus) == sum(a):
            v += (k * symmetric_character(a, tuple(plus)) *
                  symmetric_character(b, tuple(minus)))
    if not e:
        return v
    d = 0
    if all(len(c) % 2 == 0 for c in cyc):
        d = symmetric_character(a, tuple(len(c)//2 for c in cyc))
        for c in watch(cyc):
            d *= sign(c[::2]) + sign(c[1::2])
    return Q(v + e*d, 2)


def verify(g, w, path, f, key):
    # Check group membership and rebuild the index, rather than trusting a
    # sign window, length, block label, or first-pass failure flag.
    if sorted(map(abs, w)) != list(range(1, N+1)):
        return False
    if g == "D" and (N < 4 or sum(i < 0 for i in w) % 2):
        return False
    u = ident(N)
    for s in watch(path):
        if s not in gens(g, N) or down(u, s, g):
            return False
        u = step(u, s, g)
    if u != w:
        return False
    L = len(path)
    labels = tuple(irreps(g, N))
    if any(i not in labels or len(p) > L+1 for i, p in watch(f.items())):
        return False
    raw = {i: [0]*(L+1) for i in watch(labels)}
    for v in watch(subwords(g, path)):
        p = bar_kl(g, v, w)
        vp = word(g, v)
        for j in watch(range(L+1)):
            q = 2+j
            k = value(p, q)
            for i in watch(labels):
                a, b, e = i
                t = check_matrix_trace(g, a, b, vp, q, False)
                if e:
                    t = Q(1, 2)*(t + e*check_matrix_trace(g, a, b, vp, q, True))
                raw[i][j] += k*t
    target = {}
    for i in watch(labels):
        row = [0]*(L+1)
        for h in watch(labels):
            k = pairing(g, N, i, h)
            if k:
                for j in watch(range(L+1)):
                    row[j] += k*raw[h][j]
        target[i] = row
    for cyc in watch(classes(g)):
        rhs, lhs = [0]*(L+1), [0]*(L+1)
        for i, p in watch(f.items()):
            k = block_character(i, cyc)
            if k:
                for j in watch(range(L+1)):
                    rhs[j] += k*value(p, 2+j)
        for i in watch(labels):
            k = ordinary_character(i, cyc)
            if k:
                for j in watch(range(L+1)):
                    lhs[j] += k*target[i][j]
        if rhs != lhs:
            return False

    p = f[key] + (0,)*(L+1-len(f[key]))
    return (any(Q(x).denominator != 1 or x < 0 for x in watch(p)) or
            any(p[i] > p[i+1] and p[j] < p[j+1]
                for i in watch(range(L)) for j in watch(range(i+1, L))))


def main():
    global LIMIT
    counts, complete = {}, set()
    witness = None
    status, note = "none_found", "No violation was found in the stated range."
    verifying = False
    try:
        # Strict reading: use complex groups and regular semisimple fibers,
        # ordered (even for repeated sizes) blocks, and ± swap eigenspaces,
        # not log-concavity or a smooth-index restriction. A complex example
        # suffices to refute the universal claim; absence is only a search result.
        for L in watch(range(MAX_LENGTH + 1)):
            for g in ("B", "D"):
                counts[L, g] = 0
                for w, path in watch(layer(g, N, L)):
                    factors, outer = support(g, path)
                    key = examine(g, factors, outer)
                    if key is not None:
                        verifying = True
                        LIMIT = HARD_LIMIT
                        f = expansion(g, factors, outer)
                        if not verify(g, w, path, f, key):
                            raise ArithmeticError("independent character comparison failed")
                        a, b, e = key
                        witness = {
                            "field": "C", "group": "SO(17)" if g == "B" else "SO(16)",
                            "torus_coordinates_of_x": [2**i for i in range(1, N+1)],
                            "simple_roots": ("s0=e1; " if g == "B" else "s0=e1+e2; ")
                                            + "si=e(i+1)-ei for 1<=i<=7",
                            "word_left_to_right": path, "signed_window": w,
                            "lambda": a, "mu": b, "swap_eigenvalue": e or None,
                            "coefficients_from_degree_zero": [
                                int(x) if x.denominator == 1 else str(x) for x in f[key]]
                        }
                        counts[L, g] += 1
                        status = "counterexample"
                        note = "The coefficient failure was verified against the full character on every conjugacy class."
                        break
                    counts[L, g] += 1
                if witness is not None:
                    break
                complete.add((L, g))
            if witness is not None:
                break
    except OutOfTime:
        if verifying:
            status, note = "error", "Independent verification did not finish before the deadline."
        else:
            note = "The time budget ended without a counterexample among the completed cases."
    except Exception as exc:
        status, witness = "error", None
        note = "The computation stopped with " + type(exc).__name__ + ": " + str(exc).rstrip(".") + "."

    pieces = []
    for (length, g), n in sorted(counts.items()):
        name = "B8/C8" if g == "B" else "D8"
        pieces.append("%s length %d: %s (%d)" %
                      (name, length, "all" if (length, g) in complete else "first", n))
    checked = ("Over C; within each length in lexicographic order of reduced words "
               "formed by recursively stripping the least right descent; " +
               ("; ".join(pieces) if pieces else "no completed cases"))
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
