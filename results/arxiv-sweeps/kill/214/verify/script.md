```python
import json
from collections import Counter
from functools import reduce
from itertools import product
from math import gcd

from sympy import Matrix, Poly, cancel, eye, floor, symbols
from sympy.matrices.normalforms import hermite_normal_form


WITNESS = r'''{
  "n": 13,
  "ambient_lattice": "Z^14",
  "coordinates": ["x","y","z1","z2","z3","z4","z5","z6","z7","z8","z9","z10","u","h"],
  "height": "h",
  "sigma": "(x,y,z,u,h) -> (u-x,y,z,u,h)",
  "vertices": [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,1],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,1],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,1],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,1],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,1],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,1],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,1],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,1],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,13,13,13,13,13,13,13,13,10,14,0,1],
    [0,1,0,0,0,0,0,0,0,0,0,0,1,1],
    [1,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [1,1,0,0,0,0,0,0,0,0,0,0,1,1]
  ],
  "nonvertex_lattice_points": [[0,0,1,1,1,1,1,1,1,1,1,1,0,1]],
  "p": 13, "q": 1, "lattice_point_count": 16, "normalized_volume": 28,
  "A_low_to_high": [1,2,2,3,3,3,3,2,3,3,2,1],
  "B_low_to_high": [1,0,2,1,1,3,-1,4,-1,3,0,1],
  "violating_degree": 7
}'''

t = symbols("t")


def cone_series(rays):
    """Return the exact lattice-point height series and all height-one points."""
    U = Matrix(rays).T
    m = U.cols
    H = hermite_normal_form(U.T).T
    if H.shape != (m, m) or any(v[-1] <= 0 for v in rays):
        raise ValueError("Expected independent positive-height rays.")

    # H has the same integer row lattice as U, so U*a is integral iff H*a
    # is integral, even in a lower-dimensional cone. Since H is triangular,
    # its diagonal bounds give representatives of Z^m / H Z^m.
    inv = H.inv()
    counts = Counter()
    height_one = {v for v in rays if v[-1] == 1}
    for r in product(*(range(int(H[i, i])) for i in range(m))):
        a = (inv * Matrix(r)).applyfunc(lambda x: x - floor(x))
        point = U * a
        if not all(x.is_integer for x in point):
            raise ArithmeticError("Nonintegral fundamental parallelepiped point.")
        h = int(point[-1])
        counts[h] += 1
        if h == 1:
            height_one.add(tuple(map(int, point)))

    # Every cone lattice point is uniquely a half-open parallelepiped point
    # plus a nonnegative integer combination of rays.
    denominator = 1
    for v in rays:
        denominator *= 1 - t**v[-1]
    return sum(c * t**h for h, c in counts.items()) / denominator, height_one


def check(w):
    names = w["coordinates"]
    d, n = len(names), w["n"]
    expected = ["x", "y"] + [f"z{i+1}" for i in range(d - 4)] + ["u", "h"]
    if (names != expected or w["height"] != "h"
            or w["sigma"].replace(" ", "") != "(x,y,z,u,h)->(u-x,y,z,u,h)"):
        raise ValueError("Unrecognized coordinate, height, or involution description.")
    if w["ambient_lattice"] != f"Z^{d}" or d != n + 1:
        return False, "The ambient lattice does not have the required rank."

    V = list(dict.fromkeys(map(tuple, w["vertices"])))
    if not V or any(len(v) != d or any(type(x) is not int for x in v)
                    or v[-1] != 1 for v in V):
        return False, "The input does not give a nonempty lattice polytope at height one."
    M = Matrix(V).T
    if M.rank() != d:
        return False, "The polytope does not have the required affine dimension."

    I = eye(d)
    S = I.copy()
    S[0, 0], S[0, d - 2] = -1, 1

    def sigma(v):
        return tuple(map(int, S * Matrix(v)))

    # The height is onto since it is the last coordinate on Z^d.
    if S*S != I or I[-1, :] * S != I[-1, :] or {sigma(v) for v in V} != set(V):
        return False, "The specified map is not a height-preserving involution preserving the vertex set."
    p = d - (S - I).rank()
    q = d - (S + I).rank()

    relations = M.nullspace()
    if len(relations) != 1:
        raise ValueError("Expected a unique affine dependence for this witness.")
    pos = [i for i, x in enumerate(relations[0]) if x > 0]
    neg = [i for i, x in enumerate(relations[0]) if x < 0]
    if len(pos) != 2:
        pos, neg = neg, pos
    if len(pos) != 2 or len(neg) < 2:
        raise ValueError("Expected a two-cone decomposition with all generators extreme.")

    # In any nonnegative representation, subtract the oriented dependence
    # until a positive-side coefficient first vanishes. This representative
    # is unique, so the two cones intersect exactly where both vanish.
    def omit(*indices):
        return cone_series([v for i, v in enumerate(V) if i not in indices])

    left, lp = omit(pos[0])
    right, rp = omit(pos[1])
    shared, _ = omit(*pos)
    points = lp | rp
    A = Poly(cancel((1 - t)**(n + 1) * (left + right - shared)), t, domain="ZZ")
    if len(points) != n + 1 + A.nth(1):
        raise ArithmeticError("Height-one enumeration disagrees with the height series.")

    # Averaging an invariant convex set gives its fixed section. Keep twice
    # the averages as integer keys; primitive rays retain their true heights.
    image = {v: tuple(a + b for a, b in zip(v, sigma(v))) for v in points}
    projected = {image[v] for v in V}
    fixed_rays = []
    for v in projected:
        g = reduce(gcd, v)
        fixed_rays.append(tuple(x // g for x in v))
    fixed_series, _ = cone_series(fixed_rays)
    b = cancel((1 - t)**p * (1 + t)**q * fixed_series)
    if not b.is_polynomial(t):
        return False, "The exact fixed-section series gives a nonpolynomial B."
    B = Poly(b, t, domain="ZZ")
    degree = next((i for i in range(max(A.degree(), B.degree()) + 1)
                   if abs(B.nth(i)) > A.nth(i)), None)
    if degree is None:
        return False, "No coefficient of B exceeds the corresponding coefficient of A in absolute value."

    # Both signs of the unique dependence occur at least twice, proving every
    # listed generator extreme: a nonvertex would give a one-against-many
    # dependence. Any proper invariant Q therefore misses a whole vertex orbit.
    # Test the largest lattice subpolytope allowed by each such omission.
    # The independent fixed rays certified above make R a simplex, so equality
    # of fixed sections is equivalent to hitting every projected vertex.
    for orbit in {frozenset((v, sigma(v))) for v in V}:
        kept = points - orbit
        if projected <= {image[v] for v in kept} and Matrix(list(kept)).rank() == d:
            return False, "Deleting a vertex orbit leaves a proper full-dimensional invariant lattice subpolytope with the same fixed section."

    volume, a2 = A.eval(1), A.nth(2)
    if len(points) == n + 2 and volume == 4 and a2 == 0:
        return False, "The minimal counterexample satisfies all three proposed conclusions."
    return True, (
        f"The witness is minimal with polynomial B and |[t^{degree}]B| = "
        f"{abs(B.nth(degree))} > {A.nth(degree)} = [t^{degree}]A, yet it has "
        f"{len(points)} lattice points, A(1) = {volume}, and [t^2]A = {a2}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
