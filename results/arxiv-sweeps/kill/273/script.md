```python
import time

START = time.monotonic()
DEADLINE = START + 865  # Leave time for unwinding and emitting the result.

import json
from functools import lru_cache
from itertools import combinations
from math import comb, gcd


# Strict reading: the deletion must be at a double point of one of the two
# NAMED sources, up to complex projectivity. Failure to match either source
# refutes this statement, but need not refute unrestricted free completion.
#
# Search over K = Q(sqrt(-3)). This is a restriction on the search, not on
# projective equivalence, invariant lines, or the field of a possible basis.
# Every pencil cross-ratio of a K arrangement lies in K. In the icosahedral
# source there are six fivefold axes, two on each mirror. Two deletions leave
# an intact fivefold pencil, where four consecutive directions have cross-ratio
# sin(2*pi/5)/sin(pi/5), irrational in Q(sqrt(5)). In the monomial source a
# double-point deletion removes at most one member of each sixfold pencil
# {0,infinity,1,-1,i,-i}. Any five of these include a non-real cross-ratio
# in Q(i). Both source fields intersect K in Q. Thus NO searched arrangement
# can be such a deletion, even by a projectivity over C. This rules out the
# required named pair regardless of its invariance and freeness properties.
# Before reporting a witness we independently check the obstruction on EVERY
# actual double-point deletion, without using the pencil descriptions above.


class OutOfTime(Exception):
    pass


class Found(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def timed(iterable):
    for item in iterable:
        tick()
        yield item


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# (a,b) represents a+b*sqrt(d). Homogeneous operations need no denominators.
K = -3
Z, O = (0, 0), (1, 0)
ZERO3 = (Z, Z, Z)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def scale(x, n):
    return x[0] * n, x[1] * n


def mul(x, y, d=K):
    a, b = x
    c, e = y
    return a*c + d*b*e, a*e + b*c


def minor(x, y, i, j, d):
    return sub(mul(x[i], y[j], d), mul(x[j], y[i], d))


def cross(x, y, d=K):
    return tuple(minor(x, y, i, j, d) for i, j in ((1, 2), (2, 0), (0, 1)))


def dot(x, y, d):
    return add(add(mul(x[0], y[0], d), mul(x[1], y[1], d)), mul(x[2], y[2], d))


def canonical(v, d=K):
    a, b = next(x for x in v if x != Z)
    w = tuple(mul(x, (a, -b), d) for x in v)
    g = 0
    for u, t in w:
        g = gcd(gcd(g, u), t)
    if next(x for x in w if x != Z)[0] < 0:
        g = -g
    return tuple((u // g, t // g) for u, t in w)


def axes():
    return [tuple(O if i == j else Z for i in range(3)) for j in range(3)]


def binomial_line(j, one, unit, d):
    v = [Z, Z, Z]
    v[j], v[(j+1) % 3] = one, scale(unit, -1)
    return canonical(v, d)


def catalogues():
    # R: primitive rational normals of height <= 2, positive first nonzero
    # coefficient, ordered by (height, l1 norm, signed coefficient tuple).
    small = range(-2, 3)
    rational = []
    for a in timed(small):
        for b in small:
            for c in small:
                v = (a, b, c)
                if gcd(gcd(a, b), c) == 1 and next(x for x in v if x) > 0:
                    rational.append(v)
    rational.sort(key=lambda v: (max(map(abs, v)), sum(map(abs, v)), v))
    rational = [tuple((a, 0) for a in v) for v in rational]

    # units[k] = 2*exp(k*pi*i/3), in exact coordinates.
    units = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    order = (0, 2, 4, 1, 3, 5)
    fermat = axes() + [binomial_line(j, units[0], units[k], K)
                       for k in order for j in range(3)]
    ternary = [(a, b) for a in order for b in order]
    hessian = list(fermat[:12])
    for parity in (0, 1):
        for a, b in ternary:
            if ((a % 2) | (b % 2)) == parity:
                hessian.append(canonical((units[0], units[a], units[b])))
        if parity == 0:
            hessian.extend(fermat[12:])
    pools = {"R": rational, "F": fermat, "H": hessian}
    for pool in pools.values():
        require(len(set(pool)) == len(pool), "duplicate catalogue line")
    return pools


def incidence_bits(pool):
    # Local point numbers keep each mask at most len(pool)-1 bits wide.
    table = []
    for i, h in timed(enumerate(pool)):
        ids, row = {}, []
        for j, g in timed(enumerate(pool)):
            if i == j:
                row.append(0)
            else:
                p = canonical(cross(h, g))
                row.append(1 << ids.setdefault(p, len(ids)))
        table.append(row)
    return table


@lru_cache(maxsize=16)
def mons(r):
    return tuple((i, j, r-i-j) for i in range(r+1) for j in range(r-i+1))


@lru_cache(maxsize=8)
def log_columns(r):
    return tuple((s, i, j, k) for s in range(3) for i, j, k in mons(r)
                 if s != 2 or k == 0)


@lru_cache(maxsize=192)
def log_rows(h, r):
    # Logarithmic vector fields modulo multiples of E=(x,y,z) identify
    # with M: subtract (D(Q)/(13Q))*E. Fix the Euler gauge by requiring the
    # third component to have no z-divisible terms. D(h)|_h is binary of
    # degree r, so r+1 distinct evaluations test its vanishing identically.
    j = next(s for s in range(3) if h[s] != Z)
    i, k = (j+1) % 3, (j+2) % 3
    rows = []
    for t in timed(range(r+1)):
        p = [Z, Z, Z]
        p[i], p[k] = h[j], scale(h[j], t)
        p[j] = scale(add(h[i], scale(h[k], t)), -1)
        powers = []
        for u in canonical(p):
            pw = [O]
            for _ in range(r):
                pw.append(mul(pw[-1], u))
            powers.append(pw)
        values = {(a, b, c): mul(mul(powers[0][a], powers[1][b]), powers[2][c])
                  for a, b, c in mons(r)}
        rows.append(tuple(mul(h[s], values[a, b, c])
                          for s, a, b, c in log_columns(r)))
    return tuple(rows)


P = 1009
ROOT = next(i for i in range(P) if (i*i + 3) % P == 0)


@lru_cache(maxsize=192)
def mod_rows(h):
    return tuple(tuple((a + ROOT*b) % P for a, b in row)
                 for row in log_rows(h, 5))


def full_mod_rank(lines):
    # A nonzero minor after specialization certifies a nonzero minor in K.
    # A rank drop here decides nothing and always goes to exact elimination.
    n = len(log_columns(5))
    piv = {}
    for h in timed(lines):
        for row in timed(mod_rows(h)):
            v = list(row)
            for j in range(n):
                a = v[j]
                if not a:
                    continue
                u = piv.get(j)
                if u is None:
                    inv = pow(a, P-2, P)
                    piv[j] = [x*inv % P for x in v[j:]]
                    if len(piv) == n:
                        return True
                    break
                v[j:] = [(x-a*y) % P for x, y in zip(v[j:], u)]
    return False


def exact_nullity(rows, n):
    # Restrict scalars K -> Q, then do primitive integer row elimination.
    # Rank doubles; this also gives the rank over C by scalar extension.
    piv = {}
    for row in timed(rows):
        real, imag = {}, {}
        for j, (a, b) in enumerate(row):
            if a:
                real[2*j] = imag[2*j+1] = a
            if b:
                real[2*j+1], imag[2*j] = K*b, b
        for v in (real, imag):
            while v:
                tick()
                j = min(v)
                u = piv.get(j)
                if u is None:
                    piv[j] = v
                    break
                a, b = v[j], u[j]
                g = gcd(a, b)
                a, b = a // g, b // g
                if b != 1:
                    v = {k: b*x for k, x in v.items()}
                for k, x in u.items():
                    y = v.get(k, 0) - a*x
                    if y:
                        v[k] = y
                    else:
                        v.pop(k, None)
                content = 0
                for x in v.values():
                    content = gcd(content, x)
                    if content == 1:
                        break
                if content > 1:
                    v = {k: x // content for k, x in v.items()}
        if len(piv) == 2*n:
            return 0
    require(len(piv) % 2 == 0, "odd restricted-scalar rank")
    return n - len(piv)//2


def log_dim(lines, r):
    return exact_nullity((v for h in lines for v in log_rows(h, r)),
                         len(log_columns(r)))


def eligible(lines):
    if full_mod_rank(lines) or log_dim(lines, 5) != 1:
        return False
    # dim M_5 = 1 excludes any lower relation (multiply it by monomials).
    # Its generator is primitive, so its K(x,y,z)-proportional degree-seven
    # relations are exactly its six quadratic multiples.
    #
    # If free, a homogeneous basis has degrees summing to 12: adjoining E
    # gives a logarithmic basis whose determinant is a scalar times Q
    # (localize at each height-one prime: precisely one simple vanishing
    # along each line, none elsewhere). Hence freeness would give (5,7).
    # Conversely ANY independent degree-seven relation makes the determinant
    # with E and the degree-five relation nonzero of degree 13, divisible by
    # every line, hence equal to cQ. Cramer's rule then gives a logarithmic
    # basis and therefore a basis of M. No defect-stratum assumption needed.
    return log_dim(lines, 7) == 6


def verify_geometry(lines):
    # Recount pencils by triple determinants, without the search bit tables.
    require(len(lines) == 13 and ZERO3 not in lines, "invalid line list")
    counts = []
    for i, h in timed(enumerate(lines)):
        reps = []
        for j, g in timed(enumerate(lines)):
            if i == j:
                continue
            p = cross(h, g)
            require(p != ZERO3, "proportional witness lines")
            if all(dot(p, k, K) != Z for k in reps):
                reps.append(g)
        counts.append(len(reps))
    require(1 < max(counts) <= 6, "concurrency or per-line bound failed")


def verify_module(lines):
    # Independent equation construction: multiply out Q and build the actual
    # coefficient matrices for (A,B,C) -> A*Q_x+B*Q_y+C*Q_z, with no gauge.
    q = {(0, 0, 0): O}
    for h in timed(lines):
        nxt = {}
        for e, value in timed(q.items()):
            for s in range(3):
                if h[s] != Z:
                    f = list(e)
                    f[s] += 1
                    f = tuple(f)
                    nxt[f] = add(nxt.get(f, Z), mul(value, h[s]))
        q = {e: x for e, x in nxt.items() if x != Z}
    grad = [{}, {}, {}]
    for e, x in timed(q.items()):
        for s in range(3):
            if e[s]:
                f = list(e)
                f[s] -= 1
                grad[s][tuple(f)] = scale(x, e[s])
    for r, want in ((4, 0), (5, 1), (7, 6)):
        tick()
        m = mons(r)
        n = 3*len(m)
        mat = {e: [Z]*n for e in mons(r+12)}
        for s in range(3):
            for j, (a, b, c) in timed(enumerate(m)):
                for (u, v, w), x in grad[s].items():
                    mat[a+u, b+v, c+w][s*len(m)+j] = x
        require(exact_nullity(mat.values(), n) == want,
                "direct Jacobian nullity disagrees in degree " + str(r))


def icosahedral_mirrors():
    # Use the vertices of an actual centered regular icosahedron, scaled by
    # two. Every mirror moves some vertex, so its normal occurs among the
    # pair differences. Accept exactly the reflections preserving all vertices.
    d = 5
    vertices = set()
    for a in (-1, 1):
        for b in (-1, 1):
            v = (Z, (2*a, 0), (b, b))
            for j in range(3):
                vertices.add(v[j:] + v[:j])
    normals = set()
    for v, w in timed(combinations(sorted(vertices), 2)):
        normals.add(canonical(tuple(sub(x, y) for x, y in zip(v, w)), d))
    mirrors = []
    for h in timed(sorted(normals)):
        hh = dot(h, h, d)
        scaled = {tuple(mul(hh, x, d) for x in v) for v in vertices}
        for v in timed(vertices):
            t = scale(dot(v, h, d), 2)
            image = tuple(sub(mul(hh, x, d), mul(t, y, d)) for x, y in zip(v, h))
            if image not in scaled:
                break
        else:
            mirrors.append(h)
    require(len(mirrors) == 15, "icosahedral reconstruction failed")
    return mirrors


def obstructed_quartet(lines, d):
    for u, v, w, h in timed(combinations(lines, 4)):
        p = cross(u, v, d)
        if dot(w, p, d) != Z or dot(h, p, d) != Z:
            continue
        # Project the two-dimensional span of the forms isomorphically to
        # two coordinates, then evaluate the ordered pencil cross-ratio.
        i, j = next((i, j) for i, j in ((0, 1), (1, 2), (2, 0))
                    if minor(u, v, i, j, d) != Z)
        num = mul(minor(u, w, i, j, d), minor(v, h, i, j, d), d)
        den = mul(minor(u, h, i, j, d), minor(v, w, i, j, d), d)
        require(den != Z, "degenerate pencil quartet")
        if num[1]*den[0] != num[0]*den[1]:
            return True
    return False


def verify_nonclassification():
    gaussian = axes() + [binomial_line(j, O, u, -1) for j in range(3)
                         for u in (O, (0, 1), (-1, 0), (0, -1))]
    for source, d in ((gaussian, -1), (icosahedral_mirrors(), 5)):
        require(len(set(source)) == 15, "invalid source reconstruction")
        doubles = 0
        for i, j in timed(combinations(range(15), 2)):
            p = cross(source[i], source[j], d)
            left = [v for k, v in enumerate(source) if k != i and k != j]
            if any(dot(p, v, d) == Z for v in left):
                continue
            doubles += 1
            require(obstructed_quartet(left, d),
                    "unverified projective inequivalence")
        require(doubles > 0, "missing source double points")


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def search(covered):
    pools = catalogues()
    tables = {name: incidence_bits(pool) for name, pool in pools.items()}

    def grow(name, j, left, chosen, masks):
        # Choose j, then choose 'left' more indices strictly below j.
        # All descendants form one contiguous colex interval.
        tick()
        table = tables[name]
        new_masks = []
        m = 0
        for i, old in zip(chosen, masks):
            updated = old | table[i][j]
            m |= table[j][i]
            if popcount(updated) > 6 or popcount(m) > 6:
                covered[name] += comb(j, left)
                return
            new_masks.append(updated)
        chosen = chosen + (j,)
        new_masks.append(m)
        if left:
            for k in timed(range(left-1, j)):
                grow(name, k, left-1, chosen, new_masks)
            return

        if popcount(m) > 1:  # Otherwise all thirteen are concurrent.
            lines = [pools[name][i] for i in reversed(chosen)]
            if eligible(lines):
                verify_geometry(lines)
                verify_module(lines)
                verify_nonclassification()
                tick()
                witness = {
                    "field": "Q(t), t^2=-3; [a,b] means a+b*t",
                    "equations": "Each row [u,v,w] denotes u*x+v*y+w*z=0",
                    "lines": lines,
                    "refutes": "double-point deletion from either named source",
                }
                covered[name] += 1
                raise Found(witness)
        covered[name] += 1

    # Shell j has binom(j,12) raw cases. Interleave catalogues by increasing
    # shell cost, rather than exhausting a large catalogue ahead of cheap ones.
    for j in timed(range(12, max(map(len, pools.values())))):
        for name, pool in pools.items():
            if j < len(pool):
                grow(name, j, 12, (), ())


def main():
    covered = {"R": 0, "F": 0, "H": 0}
    status, witness = "none_found", None
    try:
        search(covered)
        note = "The finite catalogues were exhausted without a counterexample."
    except OutOfTime:
        note = "The time cutoff was reached without an independently verified counterexample."
    except Found as hit:
        status, witness = "counterexample", hit.args[0]
        note = "A pencil cross-ratio rules out each named deletion, without ruling out other free completions."
    except Exception as exc:
        status = "error"
        note = "Search failed with " + type(exc).__name__ + ": " + str(exc) + "."
    checked = (
        "13-subsets in the script's ordered catalogues, zero-based colex ranks "
        + ", ".join(f"{name}:[0,{n})" for name, n in covered.items())
        + "; colex rank of i_1<...<i_13 is sum(binomial(i_k,k),k=1..13); "
          "includes incidence-pruned subsets, with overlaps counted per catalogue."
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
