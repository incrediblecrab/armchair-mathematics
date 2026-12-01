```python
from time import monotonic

START = monotonic()

import json
from collections import Counter
from fractions import Fraction
from math import comb, factorial, gcd

N = 15
M = 6
DEG_CAP = 16
SCALE = factorial(DEG_CAP)
BITS = 384
BASE = 1 << BITS
HALF = BASE >> 1
MASK = BASE - 1
deadline = START + 790  # Reserve time for independent verification.
checked = 0
last_degree = -1


class StopSearch(Exception):
    pass


class Suspect(Exception):
    def __init__(self, mu, i, j, point=None, poly=None):
        self.mu, self.i, self.j = mu, i, j
        self.point, self.poly = point, poly


def tick():
    if monotonic() >= deadline:
        raise StopSearch("The wall-time budget expired")


def timed(iterable):
    for x in iterable:
        tick()
        yield x


def partitions(n, top):
    tick()
    if not n:
        yield ()
    else:
        for a in timed(range(1, min(n, top) + 1)):
            for tail in partitions(n - a, a):
                yield (a,) + tail


def merge(a, b):
    return tuple(sorted(a + b, reverse=True))


def minus(a, b):
    r = list(a)
    for x in b:  # At most N small integers.
        try:
            r.remove(x)
        except ValueError:
            return None
    return tuple(r)


def choose_parts(a, b):
    v = 1
    for x, k in Counter(b).items():
        v *= comb(a.count(x), k)
    return v


def z(a):
    v = 1
    for x, k in Counter(a).items():
        v *= x**k * factorial(k)
    return v


def lcm(a, b):
    return a // gcd(a, b) * b


def primitive(v):
    g = 0
    for x in v:  # At most p(15) = 176 entries.
        g = gcd(g, x)
        if g == 1:
            return v
    if not g:
        raise ArithmeticError("zero Gram-Schmidt vector")
    return [x // g for x in v]


# Strict reading: decreasing tuples represent multisets, () is allowed, and
# lex order is increasing. Only D_r contains the factor r. The scalar products
# defining the action use t=1, NOT the parameter used to construct the J's.
P, index, Z, mus = [], [], [], []
aug = {}


def monomial_rows(n):
    # u_a = prod multiplicity! * m_a counts injections of labeled parts into
    # variables. Multiplying u_tail by p_r either uses a new variable or
    # collides with one of the labeled parts. No set partitions are generated.
    for a in timed(reversed(P[n])):
        if not a:
            aug[a] = {(): 1}
            continue
        r, tail = a[-1], a[:-1]
        v = {merge(k, (r,)): c for k, c in aug[tail].items()}
        for s, count in timed(Counter(tail).items()):
            joined = merge(minus(tail, (s,)), (s + r,))
            for k, c in aug[joined].items():
                v[k] = v.get(k, 0) - count * c
        aug[a] = {k: c for k, c in v.items() if c}
    return [[(index[n][k], c) for k, c in aug[a].items()]
            for a in timed(P[n])]


# Bound for unpacking below. Interpolation of samples of magnitude V at
# 0,...,d gives coefficients of SCALE*H bounded by V*SCALE*(d+1)*2^d
# (use the Lagrange numerators' coefficient 1-norms). Adding ones to mu
# costs at most N!, and binomial inversion costs at most 2^N.
SAMPLE_LIMIT = (BASE // 8) // (
    SCALE * (DEG_CAP + 1) * 2**DEG_CAP * factorial(N) * 2**N
)


def sample(n, b, rows, cores):
    t = b + 1
    ps, zs = P[n], Z[n]
    size = len(ps)
    tl = [t**len(a) for a in ps]
    metric = [a * c for a, c in zip(zs, tl)]
    q, weighted, norms = [], [], []

    for row in timed(rows):
        # Project the original row onto all previously obtained orthogonal
        # rays, using a common denominator only for this one subtraction.
        ratios = []
        den = 1
        for w, h in timed(zip(weighted, norms)):
            dot = sum(c * w[i] for i, c in row)
            g = gcd(dot, h)
            ratios.append((dot // g, h // g))
            den = lcm(den, h // g)
        v = [0] * size
        for i, c in row:
            v[i] = den * c
        for u, (a, d) in timed(zip(q, ratios)):
            if a:
                f = a * (den // d)
                v = [x - f * y for x, y in zip(v, u)]
        v = primitive(v)
        w = [a * c for a, c in zip(v, metric)]
        q.append(v)
        weighted.append(w)
        norms.append(sum(x * y for x, y in zip(v, w)))

    # H_ij = [p_i] Delta(p_j). For an unnormalized orthogonal ray u,
    # its contribution is t^len(i) z_j u_i u_j times the multiplier below.
    one = index[n][(1,) * n]
    factors = {}
    maxfactor = 0
    for mu in timed(cores):
        gap = n - sum(mu)
        k = index[n][merge(mu, (1,) * gap)]
        f = [Fraction(zs[k] * u[k], factorial(gap) * u[one] * h)
             for u, h in timed(zip(q, norms))]
        den = 1
        for a in f:
            den = lcm(den, a.denominator)
        v = [a.numerator * (den // a.denominator) for a in f]
        factors[mu] = den, v
        maxfactor = max(maxfactor, max(map(abs, v)))

    # Pack a row into an integer so a linear combination computes a whole
    # column at once. The proven bound prevents carries between signed slots.
    mx = max(max(map(abs, u)) for u in timed(q))
    bits = (size * maxfactor * mx * mx).bit_length() + 2
    half, mask = 1 << (bits - 1), (1 << bits) - 1
    packed = []
    for u in timed(q):
        x = 0
        for a in reversed(u):
            x = (x << bits) + a
        packed.append(x)

    result = {}
    for mu, (den, f) in timed(factors.items()):
        cols = []
        for j, part in timed(enumerate(ps)):
            x = sum((a * u[j]) * v for a, u, v in zip(f, q, packed))
            col = []
            for i, ti in timed(enumerate(tl)):
                digit = ((x + half) & mask) - half
                x = (x - digit) >> bits
                val, rem = divmod(digit * ti * zs[j], den)
                if rem:
                    # All proper derivative terms are certified in lower
                    # degrees. Subtracting their integral values cannot make
                    # this entry integral, even before division by z_j.
                    raise Suspect(mu, ps[i], part, point=b)
                if abs(val) > SAMPLE_LIMIT:
                    raise StopSearch("The certified coefficient-packing cap was reached")
                col.append(val)
            cols.append(col)
        result[mu] = cols
    return result


def certified_actions(n, rows, cores):
    # No polynomiality or conjectural degree bound is assumed. Let A be the
    # t=1 adjoint of H. The defining operator is equivalently characterized by:
    # (1) A preserves each prefix of the monomial flag;
    # (2) A is self-adjoint at t=1+b;
    # (3) H(p_1^n) = n!/(n-m)! * p_mu p_1^(n-m).
    # Indeed (1),(2) diagonalize A on the GS rays, and (3) fixes each
    # eigenvalue because the normalized ray has p_1^n coefficient one.
    # (1),(3) are constant linear constraints, hence survive interpolation.
    # For len(i)<=len(j), (2) says
    # z_i*(1+b)^(len(j)-len(i))*H_ij = z_j*H_ji.
    # If both sides have degree <=d, agreement at d+1 nodes proves identity.
    samples = []
    ps = P[n]
    for d in timed(range(min(5, max(n - 1, 0)), DEG_CAP + 1)):
        while len(samples) <= d:
            tick()
            samples.append(sample(n, len(samples), rows, cores))
        weights = []
        for s in range(d + 1):
            w = (SCALE // factorial(d)) * (-1)**(d - s) * comb(d, s)
            for k in range(d + 1):
                if k != s:
                    w *= BASE - k
            weights.append(w)
        out = {}
        ok = True
        for mu in timed(cores):
            cols = []
            for j, J in timed(enumerate(ps)):
                data = [v[mu][j] for v in samples]
                col = []
                for i, values in timed(enumerate(zip(*data))):
                    x = sum(w * v for w, v in zip(weights, values))
                    allowed = d - max(0, len(J) - len(ps[i]))
                    # x is SCALE*H_ij(BASE). Every signed coefficient has
                    # magnitude <BASE/4, so leading degree is unambiguous.
                    if x and (allowed < 0 or
                              abs(x).bit_length() > BITS * (allowed + 1) - 1):
                        ok = False
                        break
                    col.append(x)
                if not ok:
                    break
                cols.append(col)
            if not ok:
                break
            out[mu] = cols
        if ok:
            return out
    raise StopSearch("The interpolation cap was reached without a polynomial identity certificate")


def search():
    global checked, last_degree
    for n in timed(range(N + 1)):
        ps = sorted(partitions(n, n))
        P.append(ps)
        index.append({p: i for i, p in enumerate(ps)})
        Z.append([z(p) for p in ps])
        if n <= M:
            mus.extend(ps)

    # All caches are bounded by N, M and DEG_CAP: at most 176 partitions
    # in any degree, and one packed polynomial per retained coefficient.
    history = {}
    for n in timed(range(N + 1)):
        ps = P[n]
        active = [a for a in mus if sum(a) <= n]
        cores = [a for a in active if 1 not in a]
        H = certified_actions(n, monomial_rows(n), cores)
        for j, J in timed(enumerate(ps)):
            cols = {}
            for mu in timed(active):
                core = tuple(x for x in mu if x != 1)
                # Same padded power sum; only the defining factorial changes.
                f = factorial(n - sum(core)) // factorial(n - sum(mu))
                cols[mu] = [f * x for x in H[core][j]]
            for k in timed(range(n)):
                for K in timed(P[k]):
                    left = minus(J, K)
                    if left is None:
                        continue
                    f = choose_parts(J, K)
                    dest = [index[n][merge(a, left)] for a in P[k]]
                    for mu in timed(active):
                        if sum(mu) <= k:
                            col = cols[mu]
                            for i, v in zip(dest, history[mu, K]):
                                col[i] -= f * v

            for mu in timed(mus):
                if sum(mu) > n:
                    # Zero by definition, including all lower subtractions.
                    checked += len(ps)
                    continue
                col = cols[mu]  # Encodes SCALE*z_J*c, not just SCALE*c.
                den = SCALE * Z[n][j]
                for i, x in timed(enumerate(col)):
                    orig = x
                    while x:
                        tick()
                        a = ((x + HALF) & MASK) - HALF
                        if a < 0 or a % den:
                            poly = []
                            while orig:
                                tick()
                                v = ((orig + HALF) & MASK) - HALF
                                poly.append(Fraction(v, den))
                                orig = (orig - v) >> BITS
                            raise Suspect(mu, ps[i], J, poly=poly)
                        x = (x - a) >> BITS
                    checked += 1
                if n < N:
                    history[mu, J] = col
        last_degree = n


# Independent verifier. Build p -> monomial by multiplying ordinary monomial
# symmetric functions, invert the triangular transition, and Gram-Schmidt
# successive residuals. Solve the defining scalar-product equations by
# forward substitution in monomial coordinates, not by the spectral sum.
def verifier_basis(n, b):
    ps, zs = P[n], Z[n]
    size = len(ps)
    trans = []
    for p in timed(ps):
        v = {(): 1}
        for r in timed(p):
            w = {}
            for a, c in timed(v.items()):
                dest = merge(a, (r,))
                w[dest] = w.get(dest, 0) + c * (1 + a.count(r))
                for s in set(a):
                    dest = merge(minus(a, (s,)), (s + r,))
                    w[dest] = w.get(dest, 0) + c * (1 + a.count(s + r))
            v = w
        trans.append({index[n][a]: c for a, c in v.items()})

    mono = [None] * size
    for i in timed(reversed(range(size))):
        v = [0] * size
        v[i] = factorial(n)
        for j, c in timed(trans[i].items()):
            if j != i:
                v = [a - c * u for a, u in zip(v, mono[j])]
        d = trans[i][i]
        if any(a % d for a in v):
            raise ArithmeticError("invalid inverse monomial transition")
        mono[i] = [a // d for a in v]

    met = [c * (1 + b)**len(a) for a, c in zip(ps, zs)]
    basis = []
    for i, v in timed(enumerate(mono)):
        for u, w, h, _ in timed(basis):
            dot = sum(x * y for x, y in zip(v, w))
            if dot:
                g = gcd(h, dot)
                a, c = h // g, dot // g
                v = primitive([a * x - c * y for x, y in zip(v, u)])
        w = [a * x for a, x in zip(met, v)]
        h = sum(x * y for x, y in zip(v, w))
        tri = [0] * size
        for x, row in timed(zip(v, trans)):
            if x:
                for j, c in row.items():
                    tri[j] += x * c
        if not tri[i] or any(tri[i + 1:]):
            raise ArithmeticError("verification flag is not triangular")
        basis.append((v, w, h, tri[:i + 1]))
    return trans, basis


def direct_value(mu, I, J, b):
    total = Fraction(0)
    n, m = sum(J), sum(mu)
    # Multiset binomial inversion, independent of the search's recursive
    # subtraction: z_J*c = sum_L (-1)^len(L) binom(J,L) H_(I-L,J-L).
    for k in timed(range(m, n + 1)):
        data = None
        for L in timed(P[n - k]):
            A, K = minus(I, L), minus(J, L)
            if A is None or K is None:
                continue
            if data is None:
                data = verifier_basis(k, b)
            trans, basis = data
            ai, ki = index[k][A], index[k][K]
            pad = index[k][merge(mu, (1,) * (k - m))]
            one = index[k][(1,) * k]
            functional = []  # <Delta(p_K), m_rho>_1
            for u, _, _, row in timed(basis):
                rhs = Fraction(Z[k][pad] * u[pad] * Z[k][ki] * u[ki],
                               factorial(k - m) * u[one])
                rhs -= sum(a * x for a, x in zip(row, functional) if a)
                functional.append(rhs / row[-1])
            entry = sum(c * functional[i] for i, c in trans[ai].items()) / Z[k][ai]
            total += (-1)**len(L) * choose_parts(J, L) * entry
    return total / z(J)


def verify(s):
    obj = {"mu": list(s.mu), "I": list(s.i), "J": list(s.j)}
    if s.point is not None:
        v = direct_value(s.mu, s.i, s.j, s.point)
        if v.denominator == 1 and v >= 0:
            raise ArithmeticError("independent point verification disagreed")
        obj.update(b=s.point, value=str(v))
    else:
        # Even without trusting the search's degree certificate, these
        # evaluations refute N[b]. The (d+1)-st forward difference at 0
        # vanishes for this candidate of degree d, but is strictly positive
        # for any N[b] polynomial of higher degree (count surjections).
        vals = []
        for b in timed(range(len(s.poly) + 1)):
            v = direct_value(s.mu, s.i, s.j, b)
            if v != sum(a * b**i for i, a in enumerate(s.poly)):
                raise ArithmeticError("independent polynomial verification disagreed")
            vals.append(str(v))
        bad = next(i for i, a in enumerate(s.poly) if a < 0 or a.denominator != 1)
        obj.update(coefficients_low_to_high=list(map(str, s.poly)),
                   offending_power=bad, values_at_consecutive_b_from_zero=vals)
    return obj


def main():
    global deadline
    status, witness, verifying = "none_found", None, False
    try:
        try:
            search()
            note = "Every coefficient in the specified finite range belongs to N[b]."
        except Suspect as s:
            verifying = True
            deadline = START + 890
            witness = verify(s)
            status = "counterexample"
            note = "An independent solve of the defining scalar-product equations confirmed the obstruction."
    except StopSearch as exc:
        if verifying:
            status = "error"
        note = str(exc) + (" during independent verification." if verifying else ".")
    except Exception as exc:
        status = "error"
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    coverage = (
        f"First {checked} coefficients certified in N[b] in nested order "
        "(n=0..15, J of weight n in increasing lex, mu of weight 0..6 "
        "in weight then increasing lex order, I of weight n in increasing lex); "
        f"last fully completed weight {last_degree} (-1 means none)"
    )
    if witness is not None:
        coverage += "; additionally the indicated refuting triple"
    print(json.dumps(dict(status=status, checked=coverage, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
