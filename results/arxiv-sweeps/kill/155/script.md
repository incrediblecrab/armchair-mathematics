```python
import time

DEADLINE = time.monotonic() + 850

import json
from itertools import combinations, permutations
from math import isqrt, prod


# Strict reading: exact incidence of every zero of ONE polynomial on ONE
# real ellipse. The ellipse may depend on all parameters, including n.
# We impose no center, orientation, axes, or particular explicit formula:
# ruling out even an arbitrary nonzero quadratic rules out every ellipse.
#
# Figure 3 reports clustering, not an exact-incidence search range. Start
# at the cheapest degree admitting six distinct points, in the suggested
# specialization, and schedule increasing degrees through two beyond 30.
D = 1 << 72
R = 8
ZERO, ONE = (0, 0), (1, 0)


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


# Gaussian integers, never Python complex numbers.
def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def scale(k, a):
    return k * a[0], k * a[1]


def l1(a):
    return abs(a[0]) + abs(a[1])


def linf(a):
    return max(abs(a[0]), abs(a[1]))


def norm2(a):
    return a[0] ** 2 + a[1] ** 2


def polynomial(n, omega):
    # S_m(z) = U_m(z/2). Ascending coefficients.
    prev, p = [1], [0, 1]
    for _ in range(2, n + 1):
        tick()
        q = [0] + p
        for j, v in enumerate(prev):
            q[j] -= v
        prev, p = p, q
    v = ZERO
    for k in reversed(p):
        tick()
        v = (k - v[1], v[0])  # Horner at i
    f = [(k, 0) for k in p]
    f[0] = sub(f[0], mul(omega, v))
    return f


def translate(g, c):
    # Coefficients in w of g(c+w), by polynomial Horner arithmetic.
    t = [g[-1]]
    for v in reversed(g[:-1]):
        tick()
        t = ([add(v, mul(c, t[0]))]
             + [add(t[j - 1], mul(c, t[j])) for j in range(1, len(t))]
             + [t[-1]])
    return t


def isolate(f):
    n = len(f) - 1
    g = [scale(D ** (n - j), v) for j, v in enumerate(f)]
    bound = 1 + max(map(l1, f[:-1]))  # Cauchy bound for the monic f
    stack = [(0, 0, D * (1 << bound.bit_length()))]
    disks = []
    while stack:
        tick()
        x, y, h = stack.pop()
        c = (x, y)
        t = translate(g, c)
        # The square of half-width h fits in the disk of radius 2h.
        if linf(t[0]) > sum(l1(t[j]) * (2 * h) ** j for j in range(1, n + 1)):
            continue
        if h > 1:
            s = h // 2
            for dx in (-s, s):
                for dy in (-s, s):
                    stack.append((x + dx, y + dy, s))
            continue
        # Rouche against t[1]*w: exactly one zero, counting multiplicity.
        tail = l1(t[0]) + sum(l1(t[j]) * R ** j for j in range(2, n + 1))
        if R * linf(t[1]) > tail:
            if all(norm2(sub(c, b)) > (2 * R) ** 2 for b in disks):
                disks.append(c)
                if len(disks) == n:
                    break
    return disks


def excludes_conic(points):
    # Each row at the true zero is D^2 times (x^2,xy,y^2,x,y,1).
    m = [[a*a, a*b, b*b, a*D, b*D, D*D] for a, b in points]
    k = max(D, *(linf(c) for c in points))
    h, e = k*k, 2*k*R + R*R
    # Center entries have magnitude <= h; each entry error is <= e.
    # Multilinearity bounds each Leibniz product error by (h+e)^6-h^6.
    det = 0
    for p in permutations(range(6)):
        tick()
        term = prod(m[i][j] for i, j in enumerate(p))
        inv = sum(v > w for i, v in enumerate(p) for w in p[i + 1:])
        det += -term if inv % 2 else term
    return abs(det) > 720 * ((h + e) ** 6 - h ** 6)


def imul(a, b):
    v = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(v), max(v)


def box_row(c, r):
    # Here X=D*x, Y=D*y; scaling the plane preserves conic incidence.
    x = (c[0] - r, c[0] + r)
    y = (c[1] - r, c[1] + r)
    return [imul(x, x), imul(x, y), imul(y, y), x, y, (1, 1)]


def interval_det(m):
    if len(m) == 1:
        return m[0][0]
    lo = hi = 0
    for j, v in enumerate(m[0]):
        tick()
        minor = [row[:j] + row[j + 1:] for row in m[1:]]
        a, b = imul(v, interval_det(minor))
        if j % 2:
            lo -= b
            hi -= a
        else:
            lo += a
            hi += b
    return lo, hi


def centered_six(points):
    # Called only for an even sextic. Three roots and their negatives
    # exhaust its zeros if the six corresponding disks are disjoint.
    for tri in combinations(points, 3):
        tick()
        six = tri + tuple(scale(-1, c) for c in tri)
        if any(norm2(sub(a, b)) <= (2 * R) ** 2 for a, b in combinations(six, 2)):
            continue
        rows = [box_row(c, R)[:3] for c in tri]
        d = interval_det(rows)
        if d[0] <= 0 <= d[1]:
            continue
        # Cramer's rule for A*X^2+B*X*Y+C*Y^2=1. Certify A>0, 4AC>B^2.
        a, b, c = [
            interval_det([row[:j] + [(1, 1)] + row[j + 1:] for row in rows])
            for j in range(3)
        ]
        if imul(a, d)[0] > 0 and 4 * imul(a, c)[0] > imul(b, b)[1]:
            return True
    return False


def verify(w):
    # Independent verifier: no search coefficients, translated polynomials,
    # subdivision decisions, or center determinant are used here.
    alpha, kappa, n = w["alpha"], w["kappa"], w["n"]
    omega = tuple(w["omega_re_im"])
    if not (alpha > 0 and kappa != 0 and n >= 1 and norm2(omega) == 1
            and w["lambda"] == {"positive_square_root_of": alpha**2 + kappa**2}):
        raise ArithmeticError("witness outside the parameter domain")
    data = w["zero_disks"]
    d, r = data["common_denominator"], data["radius_numerator"]
    cs = [tuple(c) for c in data["center_numerators_re_im"]]
    if not 0 < r < d or len(cs) != 6:
        raise ArithmeticError("invalid disk certificate")
    for a, b in combinations(cs, 2):
        tick()
        if norm2(sub(a, b)) <= (2*r)**2:
            raise ArithmeticError("verification disks are not disjoint")

    # b_m = alpha^m U_m(i*kappa/alpha), directly from the definition.
    ik2 = (0, 2*kappa)
    b0, b1 = ONE, ik2
    for _ in range(2, n + 1):
        tick()
        b0, b1 = b1, sub(mul(ik2, b1), scale(alpha**2, b0))
    rhs = scale(d**n, mul(omega, b1))

    for c in cs:
        tick()
        # P_m(t)=(alpha*d)^m U_m((c+t)/(alpha*d)).
        # Compute P_n(0), P'_n(0), and a bound M for |P_n| on |t|=d.
        u, s = scale(2, c), (alpha*d)**2
        p0, p1 = ONE, u
        g0, g1 = ZERO, (2, 0)
        B = 2 * (l1(c) + d)
        m0, m1 = 1, B
        for _ in range(2, n + 1):
            tick()
            g0, g1 = g1, sub(add(scale(2, p1), mul(u, g1)), scale(s, g0))
            p0, p1 = p1, sub(mul(u, p1), scale(s, p0))
            m0, m1 = m1, B*m1 + s*m0
        # Cauchy's coefficient bound gives a degree >=2 tail bounded by
        # M*r^2/(d*(d-r)). Compare P_n(t)-rhs with P'_n(0)*t by Rouche.
        gap = r * isqrt(norm2(g1)) - (1 + isqrt(norm2(sub(p1, rhs))))
        if gap * d * (d - r) <= m1 * r*r:
            raise ArithmeticError("independent zero verification failed")

    lo, hi = interval_det([box_row(c, r) for c in cs])
    if lo <= 0 <= hi:
        raise ArithmeticError("independent determinant verification failed")


def main():
    done = []
    active = None

    def result(status, witness, note):
        checked = "alpha=2, kappa=1, lambda=+sqrt(5); "
        checked += "; ".join(done) if done else "no completed cases"
        if active is not None:
            checked += "; unfinished and not counted: " + active
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for n in range(6, 33):
            tick()
            for name, omega in (("1", ONE), ("-1", (-1, 0)), ("i", (0, 1))):
                tick()
                active = f"(n={n},omega={name})"
                f = polynomial(n, omega)
                cs = isolate(f)
                prefix = f"{active}: {len(cs)}/{n} distinct zeros isolated"
                count = 0
                for six in combinations(cs, 6):
                    tick()
                    count += 1
                    if not excludes_conic(six):
                        continue
                    w = {
                        "alpha": 2, "kappa": 1, "lambda": {"positive_square_root_of": 5},
                        "n": n, "omega_re_im": list(omega),
                        "zero_disks": {
                            "common_denominator": D, "radius_numerator": R,
                            "center_numerators_re_im": [list(c) for c in six],
                        },
                    }
                    verify(w)
                    done.append(f"{prefix}, refuted on six-point subset {count}")
                    active = None
                    return result("counterexample", w, "Six verified zeros admit no nonzero quadratic equation.")
                detail = f"all {count} isolated six-point subsets screened without an obstruction"
                if n == 6 and all(v == ZERO for v in f[1::2]) and centered_six(cs):
                    detail += ", positive-definite ellipse certified"
                done.append(f"{prefix}, {detail}")
                active = None
        return result("none_found", None, "The scheduled search produced no verified counterexample.")
    except TimeLimit:
        return result("none_found", None, "The wall-time budget expired without a verified counterexample.")
    except Exception as exc:
        return result("error", None, f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
