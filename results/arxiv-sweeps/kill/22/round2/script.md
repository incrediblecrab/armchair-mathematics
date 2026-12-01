```python
import time
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb
import json

START = time.monotonic()
END = START + 865
deadline = END


class Timeout(Exception):
    pass


class SizeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise Timeout()


def timed(it):
    for i, x in enumerate(it):
        if not (i & 63):
            tick()
        yield x


# A polynomial is a sparse integer coefficient table in the order A,C,q.
O = (0, 0, 0)
ONE = {O: 1}


def bump(p, key, v):
    w = p.get(key, 0) + v
    if w:
        p[key] = w
    else:
        p.pop(key, None)


def plus(p, t, sign=1):
    out = p.copy()
    for k, v in timed(t.items()):
        bump(out, k, sign * v)
    return out


def times(p, t, box=None):
    if not p or not t:
        return {}
    if len(t) > len(p):
        p, t = t, p
    out = {}
    for (a, c, z), v in timed(t.items()):
        for (i, j, k), w in timed(p.items()):
            key = (a + i, c + j, z + k)
            if box is None or (
                key[0] <= box[0] and key[1] <= box[1] and key[2] <= box[2]
            ):
                bump(out, key, v * w)
        if len(out) > 90000:
            raise SizeLimit()
    return out


def binomial(e):
    return {O: 1, (1, 1, e): -1}


def divide_binomial(p, e):
    """Divide by 1-ACq^e, or return None for nonzero remainder."""
    layers = {}
    for (a, c, z), v in timed(p.items()):
        layers.setdefault(c, {})[a, z] = v
    quotient = {}
    for c in timed(range(max(layers), 0, -1)):
        below = layers.setdefault(c - 1, {})
        for (a, z), v in timed(layers.pop(c, {}).items()):
            if a == 0 or z < e:
                return None
            quotient[a - 1, c - 1, z - e] = -v
            bump(below, (a - 1, z - e), v)
    return None if layers.get(0) else quotient


# Every denominator after the h=1 cancellation is a product of the
# distinct irreducibles 1-ACq^e (primitive linear polynomials in A).
# Thus these divisions give the generic gcd, not a specialized gcd.
def reduced(p, den):
    if not p:
        return {}, Counter()
    d = den.copy()
    if sum(p.values()) == 0:  # necessary for ANY of the binomials to divide
        for e in timed(den):
            for _ in timed(range(den[e])):
                v = divide_binomial(p, e)
                if v is None:
                    break
                p = v
                d[e] -= 1
    return p, +d


def extend(p, factors):
    for e in timed(factors.elements()):
        p = times(p, binomial(e))
    return p


def difference(f, g):
    p, d = f
    t, b = g
    common = d | b
    return reduced(plus(extend(p, common - d), extend(t, common - b), -1),
                   common)


def multiply(f, g):
    return reduced(times(f[0], g[0]), f[1] + g[1])


@lru_cache(maxsize=128)
def weight(h):
    p = {(0, 0, j): 1 for j in timed(range(h))}
    p = times(p, {O: 1, (1, 0, h - 1): 1})
    p = times(p, {O: 1, (0, 1, h - 1): 1})
    if h == 1:
        return p, Counter([1])
    return times(p, binomial(h - 2)), Counter([2*h - 3, 2*h - 1])


@lru_cache(maxsize=144)
def cell(m, k):
    """[x^(m-2k)] p_m, with independent A,C,q."""
    tick()
    if k < 0 or 2*k > m:
        return {}, Counter()
    if k == 0:
        return ONE, Counter()
    return difference(cell(m - 1, k), multiply(weight(m - 1), cell(m - 2, k - 1)))


def generic(d, u, v):
    # lambda=(2v-2,2u-1,1,0^d). Delete the monic triangular suffix.
    # Of the three remaining rows only p_(d+1) hits the middle column.
    hi, lo = d + 2*v, d + 2*u
    return difference(multiply(cell(hi, v), cell(lo, u - 1)),
                      multiply(cell(hi, v - 1), cell(lo, u)))


def verify_generic(lam, den, target):
    # Independent verifier in Z[A,C,q]/(A^(a+1),C^(c+1),q^(z+1)).
    # Build polynomials in x by the original recurrence, then take the
    # determinant in its original row/column order, not the two-term formula.
    a, c, z = target
    n = len(lam)
    degrees = [lam[i] + n - 1 - i for i in range(3)]
    xp = [[ONE], [{}, ONE]]
    rows = {}
    for h in timed(range(1, max(degrees))):
        b = {(0, 0, j): 1 for j in range(min(z + 1, h))}
        for key in ((1, 0, h-1), (0, 1, h-1)):
            b = times(b, {O: 1, key: 1}, target)
        if h > 1:
            b = times(b, {O: 1, (1, 1, h-2): -1}, target)
        for e in ([1] if h == 1 else [2*h-3, 2*h-1]):
            geom = {(j, j, e*j): 1 for j in
                    timed(range(1 + min(a, c, z // e)))}
            b = times(b, geom, target)
        prev, cur = xp
        nxt = [{}] + cur[:n-1]
        for j in timed(range(min(n, len(prev)))):
            nxt[j] = plus(nxt[j], times(b, prev[j], target), -1)
        if h in degrees:
            rows[h] = cur
        xp = [cur, nxt]
    rows[max(degrees)] = xp[1]
    if 1 in degrees:
        rows[1] = [{}, ONE]
    result = {}
    for perm in permutations(range(3)):
        t = ONE
        for m, j in zip(degrees, perm):
            col = n - 1 - j
            row = rows[m]
            t = times(t, row[col] if col < len(row) else {}, target)
        inversions = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        result = plus(result, t, (-1)**inversions)
    for e in timed(den.elements()):
        result = times(result, binomial(e), target)
    return result.get(target, 0)


def det(matrix):
    m = [row[:] for row in matrix]
    n = len(m)
    sign, prev = 1, 1
    for j in timed(range(n - 1)):
        i = next((i for i in timed(range(j, n)) if m[i][j]), None)
        if i is None:
            return 0
        if i != j:
            m[i], m[j] = m[j], m[i]
            sign = -sign
        pivot = m[j][j]
        for i in timed(range(j + 1, n)):
            for k in timed(range(j + 1, n)):
                m[i][k], rem = divmod(pivot*m[i][k] - m[i][j]*m[j][k], prev)
                if rem:
                    raise ArithmeticError("nonexact Bareiss division")
            m[i][j] = 0
        prev = pivot
    return sign*m[-1][-1]


def cheb(m, j):
    if m == -2:
        return -int(j == 0)
    if m < j or (m-j) % 2:
        return 0
    k = (m-j)//2
    return (-1)**k * comb(m-k, k)


def face(r, d, s, g):
    # In ascending degree order replace d+2i by d+2(s+gi), 0<=i<r,
    # leaving all other degrees in [0,n) fixed. Sorting yields a partition.
    n = d + 2*r - 1
    cols = list(range(d, n, 2))
    active = [d + 2*(s + g*i) for i in range(r)]
    fixed = list(range(d + 1, n, 2))
    degrees = sorted(list(range(d)) + fixed + active, reverse=True)
    lam = [m - (n-1-i) for i, m in enumerate(degrees)]
    if min(lam) < 0 or lam != sorted(lam, reverse=True):
        raise ArithmeticError("invalid shape")

    # All generic denominator factors become 1 at q=0. Thus the whole
    # q^0 face of the REDUCED numerator is F(A,C,0), without a gcd.
    # Here b1=(1+A)(1+C), b2=1-AC, and the remaining b's equal 1.
    # Matching p2,p3 and propagating the Chebyshev tail gives
    # p_m=U_m-(A+C)U_(m-2)+AC U_(m-4), m>=2, with U_-2=-1.
    triples = []
    bound = 1
    for m in timed(active):
        row = [(cheb(m, j), -cheb(m-2, j), cheb(m-4, j)) for j in cols]
        triples.append(row)
        bound *= sum(abs(x) + 2*abs(y) + abs(z) for x, y, z in row)
    # Product of row l1 norms bounds the coefficient l1 norm of the
    # determinant. Its individual A,C degrees are <=r, so signed radix
    # decoding at A=B,C=B^(r+1) is exact, including zero digits.
    B = 1 << (bound.bit_length() + 2)
    C = B**(r+1)
    mat = [[x + (B+C)*y + B*C*z for x, y, z in row] for row in triples]
    inv = sum((f > j) for f in fixed for j in cols + active)
    packed = (-1)**inv * det(mat)
    value = packed
    signs = {}
    for c, a in timed(product(range(r+1), repeat=2)):
        v = value % B
        if 2*v > B:
            v -= B
        value = (value-v)//B
        if v:
            signs.setdefault(v > 0, ((a, c, 0), v))
    if value:
        raise ArithmeticError("radix degree bound failed")
    return lam, B, C, packed, signs


def direct_face(lam, A, C):
    # No Chebyshev identity, parity factoring, or packed coefficient
    # operations here. Only remove the trailing monic triangular block.
    n = len(lam)
    k = sum(x != 0 for x in lam)
    degrees = [lam[i]+n-1-i for i in range(k)]
    p = [[1], [0, 1]]
    for h in timed(range(1, max(degrees))):
        b = (1+A)*(1+C) if h == 1 else (1-A*C if h == 2 else 1)
        row = [0] + p[-1][:n-1]
        for j in timed(range(min(n, len(p[-2])))):
            row[j] -= b*p[-2][j]
        p.append(row)
    return det([[p[m][j] if j < len(p[m]) else 0
                 for j in range(n-1, n-1-k, -1)] for m in degrees])


FACE_AXES = ([0, 1, 4, 12, 32, 64], [2, 4, 6, 9, 12], [1, 3, 8], [1, 2, 4])
nf = 0
full = {}
pending = False


def checked():
    return (
        "Entire q^0 face for the first %d (d,r,s,g) in product%s, "
        "last axis fastest: n=d+2r-1, replace degrees d+2i by d+2(s+g*i) "
        "for 0<=i<r in {0,...,n-1}, then sort descending; "
        "entire generic reduced numerator for lambda=(2v-2,2u-1,1,0^d), "
        "completed d lists by (u,v): %s"
        % (nf, str(FACE_AXES), json.dumps(full, separators=(",", ":")))
    )


def witness(lam, pairs):
    return {"n": len(lam), "lambda": lam, "coefficients": [
        {"powers_A_C_q": list(key), "value": v} for key, v in pairs
    ]}


def search():
    global deadline, nf, pending
    deadline = START + 65
    try:
        for d, r, s, g in timed(product(*FACE_AXES)):
            lam, A, C, val, signs = face(r, d, s, g)
            if nf == 0 or len(signs) == 2:
                pending = len(signs) == 2
                if pending:
                    deadline = END
                if direct_face(lam, A, C) != val:
                    raise ArithmeticError("Chebyshev and defining determinants disagree")
            nf += 1
            if len(signs) == 2:
                return ("counterexample", witness(lam, signs.values()),
                        "The verified constant-in-q face contains coefficients of both signs.")
    except Timeout:
        if pending:
            raise

    # Interleave gaps, top offsets and padding; cap individual cases so
    # that one expensive minor cannot consume the rest of the search.
    stop = START + 735
    pads = [0, 1, 3, 7, 12, 20, 32, 48, 64, 96]
    for layer in range(22):
        for i, d in enumerate(pads):
            for v in range(2, 13):
                if i + v - 2 != layer:
                    continue
                for u in range(1, v):
                    now = time.monotonic()
                    if now >= stop:
                        return ("none_found", None,
                                "No mixed signs occurred in the completed tests.")
                    deadline = min(stop, now + 4)
                    try:
                        p, den = generic(d, u, v)
                        pos, neg = None, None
                        for key, val in timed(p.items()):
                            cost = (key[0]+1)*(key[1]+1)*(key[2]+1)
                            term = (cost, key, val)
                            if val > 0 and (pos is None or term < pos):
                                pos = term
                            if val < 0 and (neg is None or term < neg):
                                neg = term
                    except (Timeout, SizeLimit):
                        continue
                    full.setdefault("%d,%d" % (u, v), []).append(d)
                    if pos is not None and neg is not None:
                        pending = True
                        deadline = END
                        lam = [2*v-2, 2*u-1, 1] + [0]*d
                        pairs = [pos[1:], neg[1:]]
                        for key, val in pairs:
                            if verify_generic(lam, den, key) != val:
                                raise ArithmeticError("independent Taylor coefficient mismatch")
                        return ("counterexample", witness(lam, pairs),
                                "Two independently recomputed coefficients of the generic reduced numerator have opposite signs.")
    return "none_found", None, "No mixed signs occurred in the completed tests."


if __name__ == "__main__":
    try:
        status, obj, note = search()
    except (Timeout, SizeLimit):
        status, obj = "error", None
        note = "A resource limit interrupted independent verification."
    except Exception as exc:
        status, obj = "error", None
        note = "Search failed with %s: %s." % (type(exc).__name__, exc)
    print(json.dumps({"status": status, "checked": checked(), "witness": obj,
                      "note": note}, separators=(",", ":")))
```
