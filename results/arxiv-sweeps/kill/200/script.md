```python
from time import monotonic

DEADLINE = monotonic() + 870

import json
from dataclasses import dataclass
from itertools import combinations


class BudgetExpired(Exception):
    pass


def timed(items):
    for item in items:
        if monotonic() >= DEADLINE:
            raise BudgetExpired
        yield item


def isign(n):
    return (n > 0) - (n < 0)


@dataclass(frozen=True)
class Z:
    """u + v*b, where b = (sqrt(5)-1)/2 and b*b = 1-b."""
    u: int
    v: int = 0

    def __add__(x, y):
        return Z(x.u + y.u, x.v + y.v)

    def __neg__(x):
        return Z(-x.u, -x.v)

    def __sub__(x, y):
        return Z(x.u - y.u, x.v - y.v)

    def __mul__(x, y):
        k = x.v * y.v
        return Z(x.u * y.u + k, x.u * y.v + x.v * y.u - k)

    def sign(x):
        # Twice x is p + q*sqrt(5); square only for opposing signs.
        p, q = 2 * x.u - x.v, x.v
        if not p:
            return isign(q)
        if not q or (p > 0) == (q > 0):
            return isign(p)
        return isign(p) * isign(p * p - 5 * q * q)

    def __lt__(x, y):
        return (x - y).sign() < 0

    def __abs__(x):
        return -x if x.sign() < 0 else x


O, U, b = Z(0), Z(1), Z(0, 1)
a = U - b
P = ((U, O), (a, U), (-a, U), (-U, O), (-a, -U), (a, -U))

# Use m=+x and e=+z: the edge runs from (1,0,-a) to (1,0,a)
# counterclockwise on the face x-b*y=1. Rotations of the regular solid
# are transitive on face-edge choices. Its vertices are given in verify().
# Reflection in z=0 makes the xy shadow equal to the central section:
# each projected point lifts at z=0 by averaging with its reflection.
# This remains true after the given rotation, scaling and translation.
# The shadow is the hexagon P: |y|<=1, |x|+b*|y|<=1.
#
# Write Q=R(P). By central symmetry the set of translations giving contact
# or overlap is P+gQ. It contains 0 in its interior, so last contact at
# d=1+g means p=(1+g,0) is on its boundary, not merely in the sum.
# Membership means u=p-g*q lies in P for some q in Q. Interior membership
# is equivalent to being able to take u interior: for the forward direction,
# represent a slightly farther point and scale both summands back toward 0.
#
# The two right edges require q.x >= 1+b*|q.y|. This also suffices:
# |q| <= sqrt(1+a*a) < 1+b, so under that condition |q.y|<1 and u.x>0
# for every 0<g<1. The other inequalities cannot bind. Strict inequality
# gives precisely the interior version. Thus equality of distances means
# max_Q(q.x-b*|q.y|) == 1, independently of scale. We can search all scales
# together and use the cheapest rational representative, 1/2, for a witness.
#
# Strict domain: no endpoint scales; theta is real, reduced to [0,pi)
# because the shadow has half-turn symmetry. Only necessity is tested.


def equations():
    # Clipping Q at y=0 makes the objective linear on each half. A maximum
    # occurs at an original vertex or at an edge crossing y=0. In the latter
    # case equality puts (1,0) on a rotated edge, so n.x*c - n.y*s = 1
    # for an edge line n.p=1 of P. Here (c,s)=(cos(theta),sin(theta)).
    # Yield A,B,L for A*c+B*s=1 with L^2=A^2+B^2-1, cheapest first.
    for sign in timed((U, -U)):
        yield O, sign, O
    for nx in timed((U, -U)):
        for minus_ny in timed((b, -b)):
            yield nx, minus_ny, b

    # At a vertex v, one of (1,k).R(v)=1 must hold, k=+b or -b.
    for x, y in timed((P[0], P[3], P[1], P[2], P[4], P[5])):
        for k in timed((b, -b)):
            yield x + k * y, k * x - y, b if y == O else a + a


def contact_sign(c, s, h):
    # All rotated coordinates below have the same positive denominator h.
    def turn(v):
        x, y = v
        return c * x - s * y, s * x + c * y

    px, py = turn(P[-1])
    best = -1
    for v in timed(P):
        x, y = turn(v)
        best = max(best, (x - b * abs(y) - h).sign())
        if py.sign() * y.sign() < 0:
            # Compare the interpolated x at y=0 to h without division.
            num = (px - h) * y - (x - h) * py
            best = max(best, num.sign() * (y - py).sign())
        if best > 0:
            break
        px, py = x, y
    return best


def verify(t_num, t_den):
    # Independent spatial last-contact test from the witness, without using
    # the hexagon, its candidate equations, or the scale-independence result.
    if t_den.sign() <= 0 or t_num.sign() <= 0:
        return False
    c = t_den * t_den - t_num * t_num
    s = Z(2) * t_num * t_den
    h = t_den * t_den + t_num * t_num
    if c == O or Z(5) * c * c == h * h:
        return False  # 90 degrees or either exceptional acute/obtuse cosine

    verts = []
    for i in timed((U, -U)):
        for j in timed((U, -U)):
            for k in timed((U, -U)):
                verts.append((i * b, j * b, k * b))
            x, y = i * a, j
            verts.extend(((x, y, O), (y, O, x), (O, x, y)))

    def rotate_scaled(v):
        x, y, z = v
        return c * x - s * y, s * x + c * y, h * z

    def dot(v, w):
        return v[0] * w[0] + v[1] * w[1] + v[2] * w[2]

    def cross(v, w):
        x, y, z = v
        X, Y, Zc = w
        return y * Zc - z * Y, z * X - x * Zc, x * Y - y * X

    edges = []
    length_sq = (a + a) * (a + a)
    for v, w in timed(combinations(verts, 2)):
        delta = tuple(v[i] - w[i] for i in range(3))
        if dot(delta, delta) == length_sq:
            edges.append(delta)
    if len(edges) != 30:
        raise ArithmeticError("invalid spatial edge reconstruction")

    rotated = [rotate_scaled(v) for v in timed(verts)]
    redges = [rotate_scaled(v) for v in timed(edges)]
    tight = False
    # Separating-axis theorem for closed convex polyhedra: face normals of
    # both solids and all edge-edge cross products suffice. Same-solid edge
    # crosses include all face normals; extra axes preserve necessity.
    for left, right in timed(((edges, edges), (redges, redges), (edges, redges))):
        for v in timed(left):
            for w in timed(right):
                n = cross(v, w)
                if n[0] == O:
                    continue  # these intervals always overlap, for every d
                r = max(dot(n, p) for p in timed(verts))
                r_rot = max(dot(n, p) for p in timed(rotated))
                # Both intervals are centrally symmetric before translation.
                # At g=1/2, d=3/2 multiply the overlap inequality by 2*h.
                gap = Z(2) * h * r + r_rot - Z(3) * h * abs(n[0])
                if gap.sign() < 0:
                    return False
                if gap == O:
                    tight = True  # this axis separates at every larger d
    return tight


def run():
    done = 0

    def partial(n):
        return (f"All 0<g<1 at the off-list twists in [0,180) degrees among "
                f"the first {n} signed roots in equations() order, "
                "taking +L before -L and zero once.")

    def result(status, checked, note, witness=None):
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for A, B, L in timed(equations()):
            h = A * A + B * B
            if h != U + L * L:
                raise ArithmeticError("incorrect line-circle discriminant")
            for ell in timed((L,) if L == O else (L, -L)):
                # Both exact intersections of the candidate line and unit circle.
                c, s = A - B * ell, B + A * ell
                den = h + c
                # t=s/(h+c); exceptional half-angle tangents are 0,b,1,1+b.
                if (s.sign() >= 0 and den.sign() > 0
                        and s not in (O, b * den, den, (U + b) * den)
                        and contact_sign(c, s, h) == 0):
                    if not verify(s, den):
                        raise ArithmeticError("candidate failed spatial verification")
                    witness = {
                        "g": "1/2",
                        "basis": "Each pair [u,v] means u+v*b, b=(sqrt(5)-1)/2; a=1-b.",
                        "tan(theta/2)": {"numerator": [s.u, s.v],
                                         "denominator": [den.u, den.v]},
                        "B": "Hull of (±b,±b,±b) and cyclic permutations of (±a,±1,0), signs independent.",
                        "face": "x-b*y=1", "m": [1, 0, 0], "e": [0, 0, 1],
                    }
                    return result("counterexample", partial(done + 1),
                                  "Spatial interval tests verify intersection at the claimed offset and separation at every larger offset.",
                                  witness)
                done += 1
        return result("none_found",
                      "Every real 0<g<1 and every twist modulo 180 degrees outside the four listed classes.",
                      "The scale-independent boundary test exhausts all possible equality angles.")
    except BudgetExpired:
        return result("none_found", partial(done),
                      "The wall-time budget expired before the search finished.")
    except Exception as exc:
        return result("error", partial(done), f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), ensure_ascii=True))
```
