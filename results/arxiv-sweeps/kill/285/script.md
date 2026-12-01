```python
import time

START = time.monotonic()
DEADLINE = START + 850  # Reserve time for independent verification and JSON output.

import json
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import factorial


class OutOfTime(Exception):
    pass


class Certified(Exception):
    def __init__(self, witness):
        self.witness = witness


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


# Strict reading: m is a positive integer, and the threshold may depend on d.
# At fixed d there are finitely many Q, so a refutation requires ONE fixed Q
# winning for unbounded m. No finite collection of wins is reported as one.
def carousel(d):
    return tuple(sum(1 << ((i + r) % d) for r in range(1, d // 2 + 1))
                 for i in range(d))


def canonical(g, mark=0):
    """Canonical rows, possible canonical-last vertices, least canonical mark."""
    n = len(g)
    best = None
    lasts = least = 0

    def visit(cells):
        nonlocal best, lasts, least
        tick()
        while True:
            tick()
            masks = [sum(1 << i for i in cell) for cell in cells]
            refined = []
            for cell in cells:
                buckets = {}
                for i in cell:
                    sig = tuple((g[i] & mask).bit_count() for mask in masks)
                    buckets.setdefault(sig, []).append(i)
                refined.extend(buckets[sig] for sig in sorted(buckets))
            if len(refined) == len(cells):
                break
            cells = refined

        for j, cell in enumerate(cells):
            if len(cell) > 1:
                for i in cell:
                    visit(cells[:j] + [[i], [v for v in cell if v != i]]
                          + cells[j + 1:])
                return

        order = [cell[0] for cell in cells]

        def image(mask):
            return sum(((mask >> v) & 1) << j for j, v in enumerate(order))

        rows = tuple(image(g[i]) for i in order)
        if best is None or rows < best:
            best, lasts, least = rows, 1 << order[-1], image(mark)
        elif rows == best:
            lasts |= 1 << order[-1]
            least = min(least, image(mark))

    visit([list(range(n))])
    return best, lasts, least


def templates(n):
    """Stream one representative per isomorphism class by canonical deletion."""
    tick()
    if n == 1:
        yield (0,)
        return
    v = n - 1
    for parent in templates(v):
        for mask in range(1 << v):
            tick()
            # Parent is canonically labelled: keep one mark per Aut(parent) orbit.
            if canonical(parent, mask)[2] != mask:
                continue
            child = tuple(row | (((mask >> i) & 1) << v)
                          for i, row in enumerate(parent)) + (((1 << v) - 1) ^ mask,)
            rows, lasts, _ = canonical(child)
            if lasts & (1 << v):
                yield rows


def expectation(g, m):
    """Exact open-word DP; delay lines stream predecessors, not a Cartesian grid."""
    d = len(g)
    n = d * m
    if not (d in (3, 5, 7) and 1 <= m <= 5):
        raise ValueError("finite DP outside its fixed workspace bounds")
    t = min(4, d)
    p = t - 1
    base = m + 1
    # Pack at most three count coordinates as independent integer lanes.
    # k records total usage of the first t colors, hence determines the one
    # unpacked inner count. It need not be truncated: it can never decrease.
    lanes = base ** p
    width = ((2 * d) ** n).bit_length()  # No carry, even before a shift/mask.
    unit = (1 << width) - 1
    shifts = [width * base ** i for i in range(p)]
    masks = [0] * p
    for lane in range(lanes):
        tick()
        field = unit << (width * lane)
        for i in range(p):
            if (lane // base ** i) % base:
                masks[i] |= field

    span = base ** (d - t)
    strides = [base ** i for i in range(d - t)]
    # At most 216 lanes per integer and 216 entries per delay line.
    delay = [deque(maxlen=s) for s in [span] * t + strides]
    pred = [[j for j in range(d) if (g[j] >> i) & 1] for i in range(d)]
    for k in range(t * m + 1):
        for pos in range(span):
            tick()
            if k == pos == 0:
                for q in delay:
                    q.append(1)  # Any first color, with no transition weight.
                continue
            end = [0] * d
            if k:
                for i in range(p):
                    end[i] = (delay[i][0] << shifts[i]) & masks[i]
                end[p] = delay[p][0]
            for j, stride in enumerate(strides):
                if (pos // stride) % base:
                    end[t + j] = delay[t + j][0]
            if k == t * m and pos == span - 1:
                words = sum(end) >> ((lanes - 1) * width)
                # Each word has (m!)^d label assignments. Distinct internal
                # edges on a labelled path are independent. There is no wrap.
                return Fraction(words * factorial(m) ** d, 1 << (n - 1))
            for i, q in enumerate(delay):
                # Twice the actual transition weight: self 1, forward 2, else 0.
                q.append(end[i] + (sum(end[j] for j in pred[i]) << 1))
    raise ArithmeticError("missing terminal state")


def rooted_regular(d):
    """All regular templates up to isomorphism, with possible rooted duplicates."""
    k = d // 2
    # 0 beats group A and loses to group B. Canonically label the two induced
    # tournaments independently, then stream binary cross matrices with margins.
    for a in templates(k):
        for b in templates(k):
            tick()
            needs = [k - row.bit_count() for row in a]
            cols = [1 + row.bit_count() for row in b]
            cross = [0] * k

            def fill(i):
                tick()
                if i == k:
                    if any(cols):
                        raise ArithmeticError("cross matrix has wrong margins")
                    left = tuple((a[h] << 1) | (cross[h] << (k + 1))
                                 for h in range(k))
                    right = tuple(1 | (b[j] << (k + 1)) |
                                  sum(1 << (h + 1) for h in range(k)
                                      if not ((cross[h] >> j) & 1))
                                  for j in range(k))
                    yield ((1 << (k + 1)) - 2,) + left + right
                    return
                forced = [j for j, c in enumerate(cols) if c == k - i]
                free = [j for j, c in enumerate(cols) if 0 < c < k - i]
                r = needs[i] - len(forced)
                if 0 <= r <= len(free):
                    for extra in combinations(free, r):
                        tick()
                        js = tuple(forced) + extra
                        cross[i] = sum(1 << j for j in js)
                        for j in js:
                            cols[j] -= 1
                        yield from fill(i + 1)
                        for j in js:
                            cols[j] += 1

            yield from fill(0)


def circulants(d):
    # Reversal x -> -x permits fixing the first difference to +1.
    k = d // 2
    for mask in range(1 << (k - 1)):
        tick()
        steps = [1] + [-r if mask & (1 << (r - 2)) else r
                       for r in range(2, k + 1)]
        yield tuple(sum(1 << ((i + r) % d) for r in steps) for i in range(d))


def bareiss(matrix):
    a = [row[:] for row in matrix]
    prev = sign = 1
    for k in range(len(a) - 1):
        tick()
        if not a[k][k]:
            j = next((j for j in range(k + 1, len(a)) if a[j][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            u = a[i][k]
            for j in range(k + 1, len(a)):
                a[i][j] = (pivot * a[i][j] - u * a[k][j]) // prev
        prev = pivot
    return sign * a[-1][-1]


# Let T=J+S be the doubled word-transition matrix, S skew, J all ones.
# For a nonnegative Perron vector x, rho(T)=(sum x)^2/(x'x) <= d.
# Equality forces x constant, hence Q regular. Every nonregular Q therefore
# loses eventually: even its unrestricted word sum is O(poly(n)*rho(T)^n).
#
# For regular Q, P=T/d is doubly stochastic. With uniform initial state,
# the doubled balanced-word sum is d^n Pr(all occupation counts equal m),
# n=dm. On 1-perp, P acts as B=S/d. Summing stationary indicator lag
# covariances gives the occupation covariance per step on this subspace:
# V=(I+B^2)(I-B^2)^(-1)/d. Indeed the lag terms are B^k+(B')^k.
# ||B||_2 <= (d-1)/d, so V is positive definite there.
#
# Dropping the last count gives a lattice local limit with central mass
# asymptotic to (2*pi*n)^(-(d-1)/2)/sqrt(det V_drop). For clarity: the
# chain is irreducible (a regular tournament cannot have a one-way cut)
# and has a loop at every state. In Fourier inversion of the word transfer
# matrix, a unit-modulus eigenvalue forces the phases on ALL loops equal
# by equality in the triangle inequality. Pinning the last phase to zero
# leaves only the origin on the torus. There the simple Perron eigenvalue
# has log expansion with uniform mean and quadratic term given by V; its
# eigenprojection has amplitude 1 at zero. Gaussian rescaling gives the
# stated equivalent, with exponential suppression off a neighborhood of 0.
# Thus the exponential rates of regular Q are IDENTICAL, but a strictly
# larger leading constant certifies a win for EVERY sufficiently large m.
# det V_drop = d^(-d)/score, using the cofactor of a matrix with kernel 1.
def score(g):
    d = len(g)
    if any(row.bit_count() != d // 2 for row in g):
        raise ArithmeticError("nonregular input to regular comparison")
    s = [[0 if i == j else 2 * ((g[i] >> j) & 1) - 1 for j in range(d)]
         for i in range(d)]
    a = [[d * (i == j) - s[i][j] for j in range(d)] for i in range(d)]
    c = []
    for i in range(d):
        tick()
        c.append([d * d * (i == j) - sum(x * y for x, y in zip(s[i], s[j]))
                  for j in range(d)])
    return Fraction(bareiss(a) ** 2, bareiss(c))


# Separate verification: rebuild transfer weights directly from the reported
# arcs and differentiate the generating function of OPEN words. This does
# not call score(), use skew-matrix identities, or reuse its determinant.
def rational_det(a):
    a = [list(map(Fraction, row)) for row in a]
    v = Fraction(1)
    for k in range(len(a)):
        tick()
        j = next((i for i in range(k, len(a)) if a[i][k]), None)
        if j is None:
            return Fraction(0)
        if j != k:
            a[j], a[k] = a[k], a[j]
            v = -v
        pivot = a[k][k]
        v *= pivot
        for i in range(k + 1, len(a)):
            if a[i][k]:
                f = a[i][k] / pivot
                for j in range(k + 1, len(a)):
                    a[i][j] -= f * a[k][j]
    return v


def direct_cov_det(d, arcs):
    if d < 3 or d % 2 != 1:
        raise ValueError("invalid witness dimension")
    t = [[int(i == j) for j in range(d)] for i in range(d)]
    for i, j in arcs:
        tick()
        if not (0 <= i < d and 0 <= j < d) or i == j or t[i][j] or t[j][i]:
            raise ValueError("invalid witness arc")
        t[i][j] = 2
    if any(sum(row) != d for row in t) or any(
            t[i][j] + t[j][i] != 2 for i in range(d) for j in range(i)):
        raise ValueError("incomplete or nonregular witness")

    # A word contributes the product of its consecutive weights, with a
    # factor exp(z_i) for EACH occurrence of i. Its normalized sum has
    # limiting log-mgf per letter h(z)=log rho((T/d) diag(exp z)).
    # Equivalently det(L+d*diag(exp(h-z_i)-1))=0, L=dI-T.
    # Multilinearity gives the first and mixed second derivatives in h-z
    # as the scaled one- and two-deletion principal minors below.
    lap = [[d * (i == j) - t[i][j] for j in range(d)] for i in range(d)]

    def minor(i, j):
        kept = [v for v in range(d) if v != i and v != j]
        return rational_det([[lap[u][v] for v in kept] for u in kept])

    b = [[0] * d for _ in range(d)]
    for i in range(d):
        tick()
        b[i][i] = d * minor(i, i)
        for j in range(i):
            tick()
            b[i][j] = b[j][i] = d * d * minor(i, j)
    total_deriv = sum(b[i][i] for i in range(d))
    if total_deriv <= 0 or any(d * b[i][i] != total_deriv for i in range(d)):
        raise ArithmeticError("uniform first derivative not verified")
    # h_i=1/d. Differentiate implicitly again, pinning z_last=0.
    sums = list(map(sum, b))
    total = sum(sums)
    hess = [[(d * (sums[i] + sums[j]) - total - d * d * b[i][j])
             / (d * d * total_deriv) for j in range(d - 1)]
            for i in range(d - 1)]
    return rational_det(hess)


def verify(g, candidate_score, reference_score):
    global DEADLINE
    DEADLINE = START + 885
    d = len(g)
    arcs = [[i, j] for i in range(d) for j in range(d) if (g[i] >> j) & 1]
    ref = [(i, j) for i in range(d) for j in range(d)
           if 0 < (j - i) % d <= (d - 1) // 2]
    qv = direct_cov_det(d, arcs)
    rv = direct_cov_det(d, ref)
    if not (0 < qv < rv and qv * candidate_score * d ** d == 1
            and rv * reference_score * d ** d == 1):
        raise ArithmeticError("independent open-word asymptotic verification failed")
    return {"d": d, "vertices": list(range(d)), "arcs": arcs,
            "m": "all sufficiently large positive integers",
            "occupation_covariance_determinant_Q": str(qv),
            "occupation_covariance_determinant_R": str(rv)}


ledger = []


def stage(label):
    entry = {"label": label, "n": 0, "wins": 0, "ties": 0, "full": False}
    ledger.append(entry)
    return entry


def finite(d, m):
    entry = stage(f"finite d={d} m={m}, canonical-deletion stream")
    ref = expectation(carousel(d), m)
    for g in templates(d):
        tick()
        x = expectation(g, m)
        entry["n"] += 1
        entry["wins"] += x > ref
        entry["ties"] += x == ref
    if entry["n"] != {3: 2, 5: 12, 7: 456}[d]:
        raise ArithmeticError("isomorphism-class count mismatch")
    entry["full"] = True


def asymptotic(d, cyclic=False):
    family = "circulant sign-mask" if cyclic else "rooted regular margin"
    entry = stage(f"leading constant d={d}, {family} stream")
    ref = score(carousel(d))
    for g in (circulants(d) if cyclic else rooted_regular(d)):
        tick()
        x = score(g)
        entry["n"] += 1
        entry["wins"] += x > ref
        entry["ties"] += x == ref
        if x > ref:
            raise Certified(verify(g, x, ref))
    entry["full"] = True


def search():
    # Small exhaustive stages first; interleave cheap asymptotic scans before
    # expensive finite diagnostics. Larger unrestricted margin scans come last.
    for d in (3, 5):
        asymptotic(d)
        for m in range(1, 6):
            finite(d, m)
    asymptotic(7)
    asymptotic(9)
    for m in (1, 2):
        finite(7, m)
    for d in (11, 13, 15, 17, 19, 21):
        asymptotic(d, cyclic=True)
    finite(7, 3)
    asymptotic(11)
    for m in (4, 5):
        finite(7, m)
    for d in (13, 15):
        asymptotic(d)


def main():
    status, witness = "none_found", None
    note = "No asymptotic violation was certified; finite wins and leading-constant ties do not refute the conjecture."
    try:
        search()
    except Certified as found:
        status, witness = "counterexample", found.witness
        note = "Independent open-word verification gives this fixed template a strictly larger asymptotic leading constant."
    except OutOfTime:
        if DEADLINE != START + 850:
            status = "error"
            note = "The independent verification timed out before certification."
    except Exception as exc:
        status = "error"
        note = f"Search failed with {type(exc).__name__}: {exc}."

    parts = ["All nonregular Q at every odd d>=3 excluded asymptotically by the Perron bound"]
    for e in ledger:
        extent = "all" if e["full"] else "first"
        parts.append(f"{e['label']}: {extent} {e['n']} entries "
                     f"({e['wins']} strict wins, {e['ties']} ties)")
    print(json.dumps({"status": status, "checked": "; ".join(parts),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
