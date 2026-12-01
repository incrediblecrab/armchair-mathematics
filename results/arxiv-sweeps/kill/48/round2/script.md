```python
from time import monotonic

START = monotonic()
import json
from functools import lru_cache
from math import comb, gcd

deadline = START + 810
MAX_S = 44


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


def admissible(m):
    a, b, c, d = m
    N = sum(m)
    return (N % 2 == 0 and all(3 <= x <= N // 2 - 3 and 2*x < N for x in m)
            and min(abs(a-b), abs(c-d)) >= 4)


# Put t=x/y. Write F=t^a P and G=Q after dehomogenizing.
# Modulo H=(t-1)^c(t+1)^d we need Q=E*t^a*P, where E is +1
# modulo (t-1)^c and -1 modulo (t+1)^d. For a residue R mod H,
# deg(R)<g iff [t^-1](t^i R/H)=0 for i=0,...,c+d-g-1:
# if deg(R)=r>=g, use i=c+d-1-r. Polynomial quotients do not
# affect [t^-1]. Thus the matrix on P is Hankel, with moments the
# difference of the residues of t^k/H at +1 and -1.
@lru_cache(maxsize=128)
def weights(c, d):
    s = c + d
    plus = tuple((-1)**(c-1-j) * (1 << j) * comb(s-2-j, c-1-j)
                 for j in range(c))
    minus = tuple((-1)**(c+j) * (1 << j) * comb(s-2-j, d-1-j)
                  for j in range(d))
    return plus, minus


@lru_cache(maxsize=8192)
def moment(c, d, k):
    # Taylor-expand the two residues; multiply both by 2^(c+d-1).
    plus, minus = weights(c, d)
    sign = -1 if k & 1 else 1
    return sum(comb(k, j) * ((plus[j] if j < c else 0)
                              - sign * (minus[j] if j < d else 0))
               for j in range(max(c, d)))


def hankel(a, c, d, rows, cols):
    h = [moment(c, d, a+i) for i in range(rows+cols-1)]
    return [h[i:i+cols] for i in range(rows)]


def determinant(M):
    # Fraction-free Bareiss elimination, including the row-swap sign.
    n = len(M)
    prev = sign = 1
    for j in range(n-1):
        tick()
        r = next((i for i in range(j, n) if M[i][j]), None)
        if r is None:
            return 0
        if r != j:
            M[r], M[j] = M[j], M[r]
            sign = -sign
        top = M[j]
        p = top[j]
        for row in M[j+1:]:
            b = row[j]
            row[j+1:] = [(p*row[i] - b*top[i]) // prev for i in range(j+1, n)]
        prev = p
    return sign * M[-1][-1]


def has_kernel(rows, width):
    pivots = {}
    for row in rows:
        tick()
        for j in range(width):
            b = row[j]
            if not b:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            top = pivots[j]
            a = top[j]
            g = gcd(a, b)
            row = [(a//g)*x - (b//g)*y for x, y in zip(row, top)]
            g = gcd(*row)
            if g > 1:
                row = [x//g for x in row]
        if len(pivots) == width:
            return False
    return len(pivots) < width


def moment_solution(v, n):
    a, b, c, d = v
    f, g = max(0, n-a+1), max(0, n-b+1)
    if f+g > c+d:
        return True
    return f > 0 and has_kernel(hankel(a, c, d, c+d-g, f), f)


def direct_solution(v, n):
    # Independent matrix from the definition. Its columns are exactly
    # the allowed homogeneous monomials, and each row is one Taylor
    # coefficient of F-G at +1 or F+G at -1. No residue formulas.
    a, b, c, d = v
    columns = ([(k, False) for k in range(a, n+1)]
               + [(k, True) for k in range(n-b+1)])
    if not columns:
        return False

    def rows():
        for root, order in ((1, c), (-1, d)):
            for j in range(order):
                tick()
                yield [(0 if k < j else
                        comb(k, j) * (-1 if root == -1 and (k-j) & 1 else 1)
                        * (-root if in_G else 1)) for k, in_G in columns]

    return has_kernel(rows(), len(columns))


def exponent(v, solution):
    # Nothing exists below min(a,b). At floor(|v|/2) there are more
    # coefficients than constraints. Multiplication by y gives monotonicity.
    lo, hi = min(v[:2])-1, sum(v)//2
    while hi-lo > 1:
        tick()
        mid = (lo+hi)//2
        if solution(v, mid):
            hi = mid
        else:
            lo = mid
    return hi


def neighborhood(m):
    yield m
    for i in range(4):
        for step in (-1, 1):
            v = list(m)
            v[i] += step
            yield tuple(v)


def gaps(m, solution):
    return [sum(v)-2*exponent(v, solution) for v in neighborhood(m)]


# For fixed s,u,d,p below, a increases by 2 at each step. Each moment
# is therefore a polynomial in q of degree <= c-1 (c>d). At the
# critical degree N/2-1 the matrix is square of size u. Its determinant
# has degree <= D=u(c-1). If nonzero, e=N/2, which cannot be a peak:
# every upper neighbor already has e<=N/2 by dimension count.
def backward_differences(values):
    out = []
    row = values
    while row:
        tick()
        out.append(row[-1])
        row = [y-x for x, y in zip(row, row[1:])]
    while out and not out[-1]:
        tick()
        out.pop()
    return out


def tail_power_coefficients(b):
    # For q=D+t, Newton's backward formula uses binom(t+j-1,j).
    # Convert to ordinary ascending coefficients, scaled by deg!.
    poly = [b[-1]]
    scale = 1
    for j in range(len(b)-2, -1, -1):
        tick()
        scale *= j+1
        poly = ([j*poly[0]+scale*b[j]]
                + [x+j*y for x, y in zip(poly, poly[1:])] + [poly[-1]])
    return poly


def variations(poly, x):
    # Signs of Taylor coefficients at x, ignoring zeros.
    a = poly.copy()
    if x:
        for i in range(len(a)-2, -1, -1):
            tick()
            for j in range(i, len(a)-1):
                a[j] += x*a[j+1]
    signs = [z > 0 for z in a if z]
    return sum(u != v for u, v in zip(signs, signs[1:]))


def positive_integer_roots(b):
    # All backward Newton basis elements are positive at t=1,2,...
    if all(x >= 0 for x in b) or all(x <= 0 for x in b):
        return
    poly = tail_power_coefficients(b)
    lo, hi, vl = 0, 1, variations(poly, 0)
    while vl:
        tick()
        vr = variations(poly, hi)
        stack = [(lo, hi, vl, vr)]
        while stack:
            tick()
            L, R, left, right = stack.pop()
            # Budan-Fourier: roots in (L,R], with multiplicity,
            # number at most V(L)-V(R). V eventually reaches zero.
            if left == right:
                continue
            if left < right:
                raise ArithmeticError("Taylor sign variation increased")
            if R-L == 1:
                value = 0
                for coefficient in reversed(poly):
                    tick()
                    value = R*value + coefficient
                if value == 0:
                    yield R
            else:
                mid = (L+R)//2
                vm = variations(poly, mid)
                stack.extend(((mid, R, vm, right), (L, mid, left, vm)))
        lo, hi, vl = hi, 2*hi, vr


def member(key, q):
    s, u, d, parity = key
    w, c = s-u, s-d
    b = c+parity+2*q
    return (b+w-u, b, c, d)


def run():
    global deadline
    last = active = None
    upto = -1
    capped = []
    verifying = False

    def result(status, note, witness=None):
        checked = (
            "Keys (s,u,d,p) in lexicographic order: 10<=s<=%d, "
            "3<=u,d<=floor((s-4)/2), p in {0,1}; w=s-u, c=s-d, "
            "b=c+p+2q, m=(b+w-u,b,c,d). " % MAX_S
            + ("No completed keys. " if last is None else
               "All keys through %s inclusive completed. " % (last,))
            + "Completed keys cover every integer q>=0 except these "
              "(key, inclusive q maximum) restrictions: %s." % capped
        )
        if active is not None and upto >= 0:
            checked += " Additionally key %s covers 0<=q<=%d." % (active, upto)
        return dict(status=status, checked=checked, witness=witness, note=note)

    def inspect(q):
        nonlocal verifying
        global deadline
        m = member(active, q)
        if not admissible(m):
            raise ArithmeticError("center failed the hypotheses")
        h = sum(m)//2
        if not moment_solution(m, h-1):
            raise ArithmeticError("determinant root failed the kernel check")
        g = gaps(m, moment_solution)
        if max(g[1:]) >= g[0]:
            return None

        verifying = True
        deadline = START + 875
        for v in (member(active, 0), member(active, 1), m):
            tick()
            if gaps(v, direct_solution) != gaps(v, moment_solution):
                raise ArithmeticError("direct divisibility and moment gaps disagree")
        return {"m": m, "gap": g[0],
                "neighbors": [{"v": v, "gap": z}
                              for v, z in zip(list(neighborhood(m))[1:], g[1:])]}

    try:
        for s in range(10, MAX_S+1):
            tick()
            for u in range(3, (s-4)//2+1):
                tick()
                for d in range(3, (s-4)//2+1):
                    tick()
                    for parity in (0, 1):
                        tick()
                        active, upto = (s, u, d, parity), -1
                        c = s-d
                        D = u*(c-1)
                        values = []
                        for q in range(D+1):
                            tick()
                            m = member(active, q)
                            if not admissible(m):
                                raise ArithmeticError("invalid family parameters")
                            z = determinant(hankel(m[0], c, d, u, u))
                            if q == 0 and ((z == 0) != direct_solution(m, sum(m)//2-1)):
                                raise ArithmeticError("initial determinant failed direct check")
                            values.append(z)
                            witness = None if z else inspect(q)
                            upto = q
                            if witness is not None:
                                return result("counterexample", "All eight gaps are strictly smaller.", witness)

                        bdiff = backward_differences(values)
                        if bdiff:
                            candidates = (D+t for t in positive_integer_roots(bdiff))
                        else:
                            # Identically singular does not imply identically a peak.
                            candidates = range(D+1, max(D, 4095)+1)
                        for q in candidates:
                            tick()
                            upto = q-1
                            witness = inspect(q)
                            upto = q
                            if witness is not None:
                                return result("counterexample", "All eight gaps are strictly smaller.", witness)
                        if not bdiff:
                            capped.append((active, upto))
                        last, active, upto = active, None, -1
        return result("none_found", "No strict peak occurred in the certified coverage.")
    except TimeUp:
        if verifying:
            return result("error", "Independent witness verification did not finish in time.")
        return result("none_found", "The search reached its time cutoff without a verified counterexample.")
    except (ArithmeticError, ValueError) as exc:
        return result("error", "Exact search failed: %s." % exc)


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
