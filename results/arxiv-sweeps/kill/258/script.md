```python
import sys
import time

sys.dont_write_bytecode = True
DEADLINE = time.monotonic() + 875

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial


# Search over C, with Betti coefficients. Use the equivalent full-flag
# formulation in the question. In particular, do NOT test unimodality.
# In D, take the literal +/- eigenspaces of simultaneous list interchange,
# not half the restricted character. Block positions, even of equal size,
# are labelled. The empty partition is allowed on either side.
N = 8
LIMIT = 16
I = tuple(range(1, N + 1))


class Timeout(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Timeout


def live(it):
    for x in it:
        tick()
        yield x


def div(x, y):
    f = Fraction(x, y)
    return f.numerator if f.denominator == 1 else f


def trim(p):
    while p and not p[-1]:
        tick()
        p.pop()
    return tuple(p)


def add(p, a, shift=0, scale=1):
    if not a or not scale:
        return
    n = len(a) + shift
    if len(p) < n:
        p.extend([0] * (n - len(p)))
    for i, t in live(enumerate(a)):
        p[i + shift] += t * scale


def mul(a, b):
    p = []
    for i, t in live(enumerate(a)):
        add(p, b, i, t)
    return trim(p)


def at(p, t):
    x = 0
    for a in live(reversed(p)):
        x = x * t + a
    return x


def interpolate(values):
    # Newton forward differences at consecutive integers starting at 2.
    v = list(values)
    basis = (1,)
    p = []
    for i in live(range(len(v))):
        add(p, basis, scale=div(v[0], factorial(i)))
        v = [b - a for a, b in zip(v, v[1:])]
        basis = mul(basis, (-2 - i, 1))
    return trim(p)


def quotient(p, h):
    # h is the parabolic length polynomial, hence monic.
    a = list(p)
    b = [0] * max(0, len(a) - len(h) + 1)
    for i in live(reversed(range(len(b)))):
        b[i] = a[i + len(h) - 1]
        add(a, h, i, -b[i])
    if any(a):
        raise ArithmeticError("nonzero parabolic-division remainder")
    return trim(b)


def step(g, p, s):
    a = list(p)
    if s:
        a[s - 1], a[s] = a[s], a[s - 1]
    elif g == "B":
        a[0] = -a[0]
    else:
        a[0], a[1] = -a[1], -a[0]
    return tuple(a)


def down(g, p, s):
    if s:
        return p[s - 1] > p[s]
    return p[0] < 0 if g == "B" else p[0] + p[1] < 0


def inv(p):
    a = [0] * N
    for i, x in enumerate(p, 1):
        a[abs(x) - 1] = i if x > 0 else -i
    return tuple(a)


@lru_cache(16384)
def word(g, p, opposite=False):
    a = []
    order = range(N - 1, -1, -1) if opposite else range(N)
    while p != I:
        tick()
        s = next(i for i in order if down(g, p, i))
        a.append(s)
        p = step(g, p, s)
    return tuple(reversed(a))


def element(g, a):
    p = I
    for s in live(a):
        p = step(g, p, s)
    return p


def tree(g, gens, depth=None, p=I, d=0):
    # Reverse search: the parent deletes the least right descent.
    tick()
    if depth is None or depth == d:
        yield p
    if depth == d:
        return
    for s in live(gens):
        if not down(g, p, s):
            v = step(g, p, s)
            if not any(down(g, v, j) for j in range(s)):
                yield from tree(g, gens, depth, v, d + 1)


def interval(g, a, i=0, p=I):
    # Unique positive distinguished subexpression for each v <= w.
    # Backwards, the next letter MUST be used iff it is a descent.
    tick()
    if i == len(a):
        yield p
    elif not down(g, p, a[i]):
        yield from interval(g, a, i + 1, p)
        yield from interval(g, a, i + 1, step(g, p, a[i]))


@lru_cache(32768)
def le(g, x, y):
    for s in live(reversed(word(g, y))):
        if down(g, x, s):
            x = step(g, x, s)
    return x == I


@lru_cache(32768)
def kl(g, x, y):
    if x == y:
        return (1,)
    if not le(g, x, y):
        return ()
    a = word(g, y)
    d = len(a) - len(word(g, x))
    if d <= 2:
        return (1,)
    s = a[-1]
    v = step(g, y, s)
    c = int(down(g, x, s))
    p = []
    add(p, kl(g, step(g, x, s), v), 1 - c)
    add(p, kl(g, x, v), c)
    for z in live(interval(g, a[:-1])):
        if not down(g, z, s) or not le(g, x, z):
            continue
        delta = len(a) - 1 - len(word(g, z))
        if delta % 2:
            b = kl(g, z, v)
            j = delta // 2
            if j < len(b):
                add(p, kl(g, x, z), j + 1, -b[j])
    return trim(p)


@lru_cache(512)
def poincare(g, S):
    a = []
    for v in live(tree(g, S)):
        add(a, (1,), len(word(g, v)))
    return tuple(a)


@lru_cache(128)
def parts(n, bound=N):
    if not n:
        return ((),)
    return tuple((i,) + a for i in live(range(min(n, bound), 0, -1))
                 for a in live(parts(n - i, i)))


def biparts(n):
    for i in live(range(n + 1)):
        for a in live(parts(i)):
            for b in live(parts(n - i)):
                yield a, b


@lru_cache(4096)
def corners(a):
    return tuple((a[:i] + ((x - 1,) if x > 1 else ()) + a[i + 1:],
                  i, x - 1)
                 for i, x in enumerate(a)
                 if i + 1 == len(a) or x > a[i + 1])


@lru_cache(8192)
def kostka(a, lam):
    if sum(a) != sum(lam):
        return 0
    if not lam:
        return 1
    k = sum(a) - lam[-1]
    ans = 0
    for b in live(parts(k)):
        v = b + (0,) * (len(a) - len(b))
        if len(b) <= len(a) and all(x >= y >= z for x, y, z
                                    in zip(a, v, a[1:] + (0,))):
            ans += kostka(b, lam[:-1])
    return ans


def symbolrow(a, m):
    return tuple(i + x for i, x in
                 enumerate((0,) * (m - len(a)) + a[::-1]))


class Data:
    def __init__(self, g):
        self.g = g
        labels = []
        for a, b in live(biparts(N)):
            if g == "B" or a > b:
                labels.append((a, b, 0))
            elif a == b:
                labels.extend([(a, b, 1), (a, b, -1)])
        # Strict dominance strictly increases sum of squares. Thus Young's
        # rule gives unit triangular columns even after D restriction/split.
        labels.sort(key=lambda t: (sum(i*i for i in t[0] + t[1]), t))
        self.L = labels
        self.cols = []
        families = {}
        for j, (a, b, e) in live(enumerate(labels)):
            col = []
            for i, (A, B, f) in live(enumerate(labels)):
                k = kostka(A, a) * kostka(B, b)
                if g == "D":
                    if e:
                        if f:
                            z = kostka(A, a)
                            k = (z*z + e*f*z) // 2
                    elif not f:
                        k += kostka(B, a) * kostka(A, b)
                if k:
                    col.append((i, k))
            if not col or col[0] != (j, 1):
                raise ArithmeticError("non-unitriangular block basis")
            self.cols.append(col)

            # Classical Lusztig Fourier pairing on principal-series symbols.
            # The distinguished symbol puts alternating singles on each row.
            if e:
                families[("deg", j)] = [(j, frozenset(), 1)]
                continue
            top = set(symbolrow(a, N + (g == "B")))
            bot = set(symbolrow(b, N))
            singles = tuple(sorted(top ^ bot))
            key = (tuple(sorted(top & bot)), singles)
            m = frozenset((bot - top) ^ set(singles[1::2]))
            den = 1 << ((len(singles) - 1) // 2)
            families.setdefault(key, []).append((j, m, den))
        self.F = [None] * len(labels)
        for group in live(families.values()):
            for i, a, den in live(group):
                self.F[i] = (den, tuple((j, (-1)**(len(a & b) % 2))
                                        for j, b, _ in group))

    def fourier(self, v):
        return [div(sum(k*v[j] for j, k in row), den)
                for den, row in live(self.F)]

    def blocks(self, v):
        v = self.fourier(v)
        for j, col in live(enumerate(self.cols)):
            if v[j]:
                for i, k in live(col[1:]):
                    v[i] -= k*v[j]
        return v


DATA = {}


def compact(g, a):
    # Slide the active coordinate intervals left, preserving their order.
    # This conjugates the simple Hecke generators by an unsigned shuffle
    # braid (length additive on either side). If node 0 is used, its
    # coordinates are fixed. In particular this does not flip a D split.
    coords = set()
    for s in live(a):
        if s:
            coords.update((s - 1, s))
        else:
            coords.add(0)
            if g == "D":
                coords.add(1)
    pos = {k: i for i, k in enumerate(sorted(coords))}
    return tuple(pos[s] if s else 0 for s in a), len(coords)


def tableaux(a, b):
    # Stream standard bitableaux. An entry records component, row, column.
    tick()
    if not (a or b):
        yield ()
    for aa, i, j in live(corners(a)):
        for t in live(tableaux(aa, b)):
            yield t + ((0, i, j),)
    for bb, i, j in live(corners(b)):
        for t in live(tableaux(a, bb)):
            yield t + ((1, i, j),)


@lru_cache(32768)
def localtrace(g, w, a, b, q, flip):
    # Ariki-Koike seminormal form; B parameters (q,-1), or (1,-1)
    # for the ambient algebra containing H(D). T_D0 = T_t T_1 T_t.
    ops = []
    for s in live(reversed(w)):
        ops.extend((0, 1, 0) if not s and g == "D" else (s,))
    plus = q if g == "B" else 1
    residues = {(h, c): (-1 if h else plus) * q**(N + c)
                for h in (0, 1) for c in range(-N, N + 1)}
    last = [-1] * (len(a) + len(b) + sum(a) + sum(b))
    for k, s in enumerate(ops):
        if s:
            last[s - 1] = last[s] = k

    def tracepath(t, target, k):
        tick()
        if k == len(ops):
            return int(t == target)
        s = ops[k]
        if not s:
            return (-1 if t[0][0] else plus) * tracepath(t, target, k + 1)
        h, r, c = x = t[s - 1]
        H, R, C = y = t[s]
        stay = ((last[s - 1] != k or x == target[s - 1]) and
                (last[s] != k or y == target[s]))
        move = ((last[s - 1] != k or y == target[s - 1]) and
                (last[s] != k or x == target[s]))
        if h == H and (r == R or c == C):
            return ((q if r == R else -1) * tracepath(t, target, k + 1)
                    if stay else 0)
        if not stay and not move:
            return 0
        u, v = residues[h, c-r], residues[H, C-R]
        diag = div((q - 1)*v, v-u)
        ans = diag * tracepath(t, target, k + 1) if stay else 0
        if move:
            t2 = t[:s-1] + (y, x) + t[s+1:]
            ans += (1 + diag) * tracepath(t2, target, k + 1)
        return ans

    ans = 0
    for t in live(tableaux(a, b)):
        target = tuple((1-h, r, c) for h, r, c in t) if flip else t
        ans += tracepath(t, target, 0)
    return div(ans, 1)


def raw(g, w, q):
    a, k = compact(g, w)

    @lru_cache(512)
    def lift(x, y):
        tick()
        if sum(x) + sum(y) == k:
            return localtrace(g, a, x, y, q, False)
        return (sum(lift(z, y) for z, _, _ in corners(x)) +
                sum(lift(x, z) for z, _, _ in corners(y)))

    out = []
    for x, y, e in live(DATA[g].L):
        t = lift(x, y)
        if e:
            # If k<n, entries outside the support cannot change component.
            diff = localtrace(g, a, x, y, q, True) if k == N else 0
            t = div(t + e*diff, 2)
        out.append(t)
    lift.cache_clear()
    return out


@lru_cache(2048)
def standard(g, w):
    # Coefficients in the requested basis of the Fourier image of T_w.
    # Their degree is <= length(w): the KL sums have that bound by
    # dimension, and the triangular KL-to-standard inversion preserves it.
    vals = [DATA[g].blocks(raw(g, w, q))
            for q in live(range(2, len(w) + 3))]
    out = []
    for j in live(range(len(DATA[g].L))):
        v = [row[j] for row in vals]
        if any(v):
            out.append((j, interpolate(v)))
    return tuple(out)


@lru_cache(256)
def full(g, w):
    # Unnormalised IC element sum_{v<=w} P_{v,w}(u) T_v, i.e. u=q
    # records cohomological degree two. No extra sign or half-length shift.
    p = element(g, w)
    out = {}
    for v in live(interval(g, w)):
        f = kl(g, v, p)
        a, _ = compact(g, word(g, v))
        for j, z in live(standard(g, word(g, element(g, a)))):
            add(out.setdefault(j, []), mul(f, z))
    return tuple((j, f) for j, z in live(out.items()) if (f := trim(z)))


# Independent checker for a suspected witness. Work with the definition in
# its equivalent full-flag character form: calculate the KL element afresh
# by its bar identity, take actual traces, and test the claimed expansion as
# a class-function identity using the literal signed action on blocks.
# This uses neither the search's KL recurrence nor its Kostka basis solve.

@lru_cache(8192)
def rpoly(g, x, y):
    if x == y:
        return (1,)
    if not le(g, x, y):
        return ()
    s = word(g, y, True)[-1]
    z = step(g, y, s)
    xs = step(g, x, s)
    if down(g, x, s):
        return rpoly(g, xs, z)
    b = rpoly(g, x, z)
    a = []
    add(a, rpoly(g, xs, z), 1)
    add(a, b, 1)
    add(a, b, scale=-1)
    return trim(a)


@lru_cache(8192)
def definition_kl(g, x, y):
    if x == y:
        return (1,)
    if not le(g, x, y):
        return ()
    cap = (len(word(g, y)) - len(word(g, x)) - 1) // 2 + 1
    a = []
    for z in live(interval(g, word(g, y, True))):
        if z != x and le(g, x, z):
            h = mul(rpoly(g, x, z), definition_kl(g, z, y))
            add(a, h[:cap], scale=-1)
    return trim(a)


@lru_cache(4096)
def young(lam, cycles):
    # Fixed labelled blocks: place each distinguishable cycle in one slot.
    if not cycles:
        return int(not any(lam))
    d = cycles[0]
    ans = 0
    for i, k in live(enumerate(lam)):
        if k >= d:
            ans += young(lam[:i] + (k-d,) + lam[i+1:], cycles[1:])
    return ans


@lru_cache(4096)
def specht(a, cycles):
    if not cycles:
        return int(not a)
    # Murnaghan-Nakayama by moving a beta-number down by a hook length.
    beta = tuple(x + len(a)-1-i for i, x in enumerate(a))
    ans = 0
    for i, x in live(enumerate(beta)):
        y = x - cycles[0]
        if y >= 0 and y not in beta:
            v = sorted(beta[:i] + beta[i+1:] + (y,), reverse=True)
            b = tuple(z for j, h in enumerate(v) if (z := h-len(v)+1+j))
            ans += (-1)**sum(y < z < x for z in beta) * specht(b, cycles[1:])
    return ans


def classes(g):
    for pos, neg in live(biparts(N)):
        if g == "D" and len(neg) % 2:
            continue
        yield pos, neg, 1
        if g == "D" and not neg and all(x % 2 == 0 for x in pos):
            yield pos, neg, -1


def classval(label, cl, blocks):
    a, b, e = label
    pos, neg, twist = cl
    cycles = pos + tuple(-x for x in neg)
    fun = young if blocks else specht

    def place(i, A, B, left, right, sign):
        tick()
        if i == len(cycles):
            return sign * fun(a, A) * fun(b, B)
        d = abs(cycles[i])
        z = 0
        if d <= left:
            z = place(i+1, A+(d,), B, left-d, right, sign)
        if d <= right:
            z += place(i+1, A, B+(d,), left, right-d,
                       -sign if cycles[i] < 0 else sign)
        return z

    z = place(0, (), (), sum(a), sum(b), 1)
    if e:
        # Trace after swapping the two lists: cycles must alternate sides.
        # Negative cycles cancel between the two choices of starting side.
        # For a split class use an unsigned representative, or its conjugate
        # by a single coordinate sign change (which anticommutes with swap).
        h = 0
        if not neg and all(x % 2 == 0 for x in pos):
            h = twist * (1 << len(pos)) * fun(a, tuple(x//2 for x in pos))
        z = div(z + e*h, 2)
    return z


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def verify(g, S, w, expansion, j, degree):
    require(g in ("B", "D") and (g != "D" or N >= 4), "wrong type")
    require(sorted(map(abs, w)) == list(I) and
            (g != "D" or sum(t < 0 for t in w) % 2 == 0), "wrong Weyl group")
    require(len(set(S)) == len(S) and all(0 <= i < N for i in S),
            "invalid parabolic")
    length = len(word(g, w, True))
    h = []
    for l in live(tree(g, S)):
        a = word(g, l, True)
        add(h, (1,), len(a))
        p = element(g, a + word(g, w, True))
        for r in live(tree(g, S)):
            z = p
            for s in live(word(g, r, True)):
                z = step(g, z, s)
            require(len(word(g, z, True)) <= length, "not double-coset maximal")

    labels = DATA[g].L
    require(all(len(p) + len(h) - 2 <= length for p in expansion.values()),
            "wrong quotient degree bound")
    value = expansion[j][degree]
    require(value < 0 or value.denominator != 1, "not a refutation")

    # Degree <= length on both sides: length+1 distinct integer evaluations
    # prove a polynomial identity, not merely agreement at one field size.
    walt = word(g, w, True)
    irr_samples = []
    for q in live(range(2, length + 3)):
        tr = [0] * len(labels)
        for v in live(interval(g, walt)):
            t = at(definition_kl(g, v, w), q)
            a = raw(g, word(g, v, True), q)
            for i, b in live(enumerate(a)):
                tr[i] += t*b
        irr_samples.append(DATA[g].fourier(tr))

    for cl in live(classes(g)):
        ir = [classval(t, cl, False) for t in live(labels)]
        bl = [(i, classval(labels[i], cl, True)) for i in live(expansion)]
        for q, tr in live(enumerate(irr_samples, 2)):
            lhs = sum(x*y for x, y in zip(ir, tr))
            rhs = at(h, q) * sum(v * at(expansion[i], q) for i, v in bl)
            require(lhs == rhs, "direct character identity failed")


def search(state):
    for d in live(range(LIMIT + 1)):
        for g in live(("B", "D")):
            if g not in DATA:
                DATA[g] = Data(g)
            for w in live(tree(g, range(N), d)):
                wi = inv(w)
                both = tuple(i for i in range(N)
                             if down(g, w, i) and down(g, wi, i))
                if not both:
                    continue
                cw, _ = compact(g, word(g, w))
                f = full(g, word(g, element(g, cw)))
                for size in live(range(1, min(3, len(both)) + 1)):
                    for S in live(combinations(both, size)):
                        h = poincare(g, S)
                        expansion = {j: quotient(z, h) for j, z in live(f)}
                        bad = next(((j, i, t) for j, z in live(expansion.items())
                                    for i, t in live(enumerate(z))
                                    if t < 0 or t.denominator != 1), None)
                        end = (d, g, word(g, w), S)
                        if bad is not None:
                            j, i, t = bad
                            state["verifying"] = True
                            verify(g, S, w, expansion, j, i)
                            state["verifying"] = False
                            a, b, e = DATA[g].L[j]
                            state["end"] = end
                            state["count"] += 1
                            return {
                                "type": g, "rank": N,
                                "G": "SO(17,C)" if g == "B" else "SO(16,C)",
                                "x_torus_coordinates": [2**k for k in I],
                                "simple_roots": (
                                    "node 0 = e1" if g == "B" else
                                    "node 0 = e1+e2"
                                ) + "; node i = e(i+1)-ei for 1<=i<=7",
                                "S": S, "w_signed_one_line": w,
                                "basis": {"lambda": a, "mu": b,
                                          "swap_eigenvalue": e or None},
                                "u_degree": i, "cohomological_degree": 2*i,
                                "value": int(t) if t.denominator == 1 else str(t)
                            }
                        state["count"] += 1
                        state["end"] = end
    return None


def main():
    state = {"count": 0, "end": None, "verifying": False}
    witness = None
    status = "none_found"
    try:
        witness = search(state)
        if witness is None:
            note = "The specified finite search finished without a counterexample."
        else:
            status = "counterexample"
            note = "The refuting coefficient was verified by a direct full-flag character identity on every conjugacy class."
    except Timeout:
        if state["verifying"]:
            status = "error"
            note = "Time expired during independent verification, so no witness is reported."
        else:
            note = "The time limit ended the search without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = "Exact computation failed: " + type(exc).__name__ + ": " + str(exc) + "."

    checked = (
        "Over C, first %d admissible (type,w,S) cases in this order: "
        "length 0..16, then B8 (=C8 calculation) before D8, then "
        "lexicographic reduced word obtained by repeatedly stripping the least "
        "right descent and reversing the stripped list (0 is the sign/fork node), "
        "then size 1..3 and lexicographic S among subsets of common left and "
        "right descents; all basis indices and even degrees per case; "
        "last inclusive (length,type,word,S)=%s"
        % (state["count"], json.dumps(state["end"], separators=(",", ":")))
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
