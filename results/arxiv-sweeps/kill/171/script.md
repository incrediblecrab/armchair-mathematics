```python
import json
import time
from fractions import Fraction
from math import isqrt

DEADLINE = time.monotonic() + 870
FIRST, LAST = 10, 1000


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Pairs (a, b) represent a + b*sqrt(2).
def mul(x, y):
    a, b = x
    c, d = y
    return a*c + 2*b*d, a*d + b*c


def scaled_difference(m, x, n, y):
    return m*x[0] - n*y[0], m*x[1] - n*y[1]


def positive(x):
    a, b = x
    if b < 0:
        return a > 0 and a*a > 2*b*b
    if a < 0:
        return 2*b*b > a*a
    return a > 0 or b > 0


def strict_excess(k):
    # Scale the suggested cut by k. For k > 1 it is strictly convex,
    # and (1,k) misses the first three vertices' circle x^2+y^2=k(x+y).
    perimeter = (4*k - 2, 1)
    # B = product(L - 2*a_i), so P^2 = B/(16*L) and B > 0.
    paired = mul((2*k - 2, 1), (2*k, 1))
    B = mul(mul(paired, paired), (4*k - 2, -1))

    # A = (2*k^2-1)/2. From tan^2(pi/5) = 5-2*sqrt(5),
    # phi_0^2 = (125+50*sqrt(5))/243. Thus we need h > 50*sqrt(5)*B.
    # Use the strict displayed premise: equality is not a counterexample.
    h = scaled_difference(243*4*(2*k*k - 1)**2, perimeter, 125, B)
    return positive(h) and positive(scaled_difference(
        1, mul(h, h), 12500, mul(B, B)
    ))


def root_bounds(m, denominator):
    """Exact rational enclosure of sqrt(m), including exact square roots."""
    radicand = m * denominator**2
    q = isqrt(radicand)
    return (Fraction(q, denominator),
            Fraction(q + (q*q != radicand), denominator))


def verify(vertices):
    # Rebuild the geometric quantities from the witness, without using k
    # or the search predicate's side, area, or indicator formulas.
    n = len(vertices)
    if n != 5:
        raise ValueError("The verifier expected a pentagon.")

    side_squares = []
    twice_area = 0
    for i, (x, y) in enumerate(vertices):
        check_time()
        end = (i + 1) % n
        u, v = vertices[end]
        dx, dy = u - x, v - y
        # Strict support at every directed edge certifies a simple convex
        # polygon in the supplied order, not merely a positive shoelace sum.
        for j, (px, py) in enumerate(vertices):
            if j not in (i, end) and dx*(py-y) - dy*(px-x) <= 0:
                raise ValueError("An edge failed the strict convexity check.")
        side_squares.append(dx*dx + dy*dy)
        twice_area += x*v - y*u
    if twice_area <= 0 or min(side_squares) <= 0:
        raise ValueError("The polygon is degenerate.")
    area = Fraction(twice_area, 2)

    ax, ay = vertices[0]
    cx, cy = vertices[2]

    def on_diameter_circle(p):
        x, y = p
        return (x-ax)*(x-cx) + (y-ay)*(y-cy) == 0

    # The first three are noncollinear, so a circle containing them is unique.
    if not on_diameter_circle(vertices[1]):
        raise ValueError("The proposed diameter circle missed the second vertex.")
    if all(on_diameter_circle(p) for p in vertices):
        raise ValueError("The polygon is cyclic.")

    for bits in (32, 64, 128, 256):
        check_time()
        den = 1 << bits
        sides = [root_bounds(s, den) for s in side_squares]
        L_lo = sum(lo for lo, hi in sides)
        L_hi = sum(hi for lo, hi in sides)
        if any(2*hi >= L_lo for lo, hi in sides):
            continue  # Need a certificate that every factor is positive.

        P2_hi = L_hi**4 / 16
        for lo, hi in sides:
            P2_hi *= 1 - 2*lo/L_hi

        # cos(2*pi/5) = (sqrt(5)-1)/4; the half-angle identity then
        # bounds tan^2(pi/5) from below. Compare using the original phi_0.
        cos_hi = (root_bounds(5, den)[1] - 1) / 4
        tan2_lo = (1 - cos_hi) / (1 + cos_hi)
        inv_phi0_sq_lo = n*n * tan2_lo * Fraction(n-2, n)**n
        if area**2 * inv_phi0_sq_lo > P2_hi:
            return
    raise ArithmeticError("The independent bounds did not certify strict excess.")


def main():
    last_checked = FIRST - 1
    status, witness = "none_found", None
    note = "No polygon in the completed range satisfied the strict premise."
    try:
        # No finite range was reported; try the suggested denominators in order.
        for k in range(FIRST, LAST + 1):
            check_time()
            if strict_excess(k):
                vertices = [(0, 0), (k, 0), (k, k), (1, k), (0, k-1)]
                verify(vertices)
                last_checked = k
                status = "counterexample"
                witness = {"k": k, "vertices": vertices}
                note = "The verified simple noncyclic pentagon satisfies phi > phi_0."
                break
            last_checked = k
    except TimeoutError:
        note = "The time budget expired before the next case was completed."
    except (ValueError, ArithmeticError) as exc:
        status, note = "error", str(exc)

    span = (f"{FIRST} <= k <= {last_checked}" if last_checked >= FIRST
            else "empty range")
    checked = (f"Integer k: {span}; ordered vertices "
               "[(0,0),(k,0),(k,k),(1,k),(0,k-1)].")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
