```python
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod

WITNESS = r'''{
  "n": 2,
  "M": "Unit S^n in R^(n+1) modulo v ~ -v",
  "metric": "unit round quotient metric",
  "scalar_curvature": 2,
  "pi": "C2 acting by the antipodal involution on S^n",
  "Bpi": "RP^infinity with its standard one-cell-per-dimension CW structure",
  "u": "[v] -> [(v,0,...)]",
  "required_skeleton_dimension": 0,
  "certificate": {
    "class": "(u^*x)^n over F2, with x the universal double-cover class",
    "cycle": "sum of all antipodal facet pairs of the cross-polytope boundary",
    "pairing": 1
  }
}'''


class InvalidWitness(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidWitness(reason)


def round_scalar(n):
    # The sphere chart y -> (y, sqrt(1-y.y)) induces
    # g_ij = delta_ij + y_i*y_j/(1-y.y). At zero, g = I and dg = 0.
    def ddg(i, j, k, l):
        return int(i == k and j == l) + int(i == l and j == k)

    # Twice the derivative in direction k of Christoffel symbol Gamma^a_bc.
    def twice_dgamma(k, a, b, c):
        return ddg(a, c, k, b) + ddg(a, b, k, c) - ddg(b, c, k, a)

    # Trace the Ricci tensor; the quadratic Christoffel terms vanish here.
    # Orthogonal transformations move this point to every other sphere point.
    return Fraction(sum(
        twice_dgamma(i, i, j, j) - twice_dgamma(j, i, i, j)
        for i in range(n) for j in range(n)
    ), 2)


def sphere_cells(n):
    # The boundary sum |v_i| = 1 is equivariantly homeomorphic to the
    # unit sphere by radial projection. Order its vertices by unsigned axis.
    axes = range(1, n + 2)
    return [
        {tuple(i * s for i, s in zip(support, signs))
         for support in combinations(axes, k)
         for signs in product((1, -1), repeat=k)}
        for k in range(1, n + 2)
    ]


def faces(simplex):
    return (simplex[:i] + simplex[i + 1:] for i in range(len(simplex)))


def orbit(simplex):
    # Retain relative signs: distinct quotient edges can have the same ends.
    return simplex if simplex[0] > 0 else tuple(-v for v in simplex)


def check_simply_connected(cells):
    vertices = {v for (v,) in cells[0]}
    reached = {min(vertices)}
    trivial = set()
    edges = sorted(cells[1])
    while reached != vertices:
        e = next((e for e in edges if (e[0] in reached) != (e[1] in reached)), None)
        require(e is not None, "The covering complex is disconnected.")
        reached.update(e)
        trivial.add(e)

    # In the edge-path presentation, spanning-tree edges are trivial.
    # Each triangle kills its remaining edge once its other two are trivial.
    triangles = [set(faces(t)) for t in cells[2]]
    while trivial != cells[1]:
        new = set()
        for triangle in triangles:
            missing = triangle - trivial
            if len(missing) == 1:
                new.update(missing)
        require(new, "The triangle relations did not certify simple connectivity.")
        trivial.update(new)


def check(w):
    n = w["n"]
    require(type(n) is int and n >= 2, "The dimension is unsupported.")
    constructors = {
        "M": "Unit S^n in R^(n+1) modulo v ~ -v",
        "metric": "unit round quotient metric",
        "pi": "C2 acting by the antipodal involution on S^n",
        "Bpi": "RP^infinity with its standard one-cell-per-dimension CW structure",
        "u": "[v] -> [(v,0,...)]",
    }
    for key, description in constructors.items():
        require(w.get(key) == description, f"The {key} description is unsupported.")

    # The sphere is a compact regular level set (normal 2v never vanishes).
    # Negation is an isometry; the sign of any nonzero coordinate separates
    # its two local sheets. The quotient is thus closed, smooth, and locally
    # isometric to the sphere.
    scalar = round_scalar(n)
    require(scalar == w["scalar_curvature"], "The claimed scalar curvature is incorrect.")
    require(scalar > 0, "The quotient metric does not have positive scalar curvature.")

    lift = sphere_cells(n)
    check_simply_connected(lift)
    quotient = [{orbit(s) for s in level} for level in lift]
    require(all(len(l) == 2 * len(q) for l, q in zip(lift, quotient)),
            "Not every quotient simplex has two lifts.")
    # The connected sphere surjects onto M and is its universal cover.
    # A deck map is determined by one vertex image, and +/-I realize both.

    # In the finite-support model of RP^infinity, choosing a unit vector
    # with a specified nonzero coordinate positive gives a local section.
    # Its sphere cover contracts by normalizing the segments v -> (0,v) -> e_1.
    # The first avoids zero by the first nonzero coordinate of v, the second
    # by orthogonality. These homotopies are continuous on each finite stage
    # into the next, hence in the CW topology. The cover is thus universal.
    # Over [(v,0,...)] its lifts are exactly +/-(v,0,...), so u pulls it
    # back to the sphere cover above.

    cert = w["certificate"]
    require(cert["class"] == "(u^*x)^n over F2, with x the universal double-cover class"
            and cert["cycle"] == "sum of all antipodal facet pairs of the cross-polytope boundary",
            "The certificate specifies an unsupported class or cycle.")

    # Choose the positive lift of each vertex. Transport along an edge
    # starting at that lift changes sheets exactly when its endpoint is negative.
    x = {e: int(e[1] < 0) for e in quotient[1]}
    require(all(sum(x[orbit(f)] for f in faces(t)) % 2 == 0 for t in quotient[2]),
            "The computed sheet changes do not form a cocycle.")

    cycle = quotient[n]
    incidence = Counter(orbit(f) for s in cycle for f in faces(s))
    require(set(incidence) == quotient[n - 1] and all(c == 2 for c in incidence.values()),
            "The facet sum does not have the required cancelling face incidences.")

    # The Alexander-Whitney cup power uses consecutive ordered edges.
    pairing = sum(prod(x[orbit(s[i:i + 2])] for i in range(n)) for s in cycle) % 2
    require(pairing == cert["pairing"], "The claimed mod-two pairing is incorrect.")
    require(pairing != 0, "The computed pairing gives no obstruction.")

    d = n - 2
    require(d == w["required_skeleton_dimension"], "The claimed skeleton dimension is incorrect.")
    # H^n of a d-dimensional CW complex vanishes for d<n. By naturality
    # and homotopy invariance, factoring up to homotopy through that skeleton
    # would force u^*(x^n) to pair to zero with every cycle.
    return (f"The round quotient has scalar curvature {scalar}, but its classifying map "
            f"cannot deform into the {d}-skeleton because its pulled-back degree-{n} "
            f"class pairs to {pairing} over F2.")


if __name__ == "__main__":
    try:
        reason = check(json.loads(WITNESS))
    except InvalidWitness as exc:
        result = {"refutes": False, "reason": str(exc)}
    else:
        result = {"refutes": True, "reason": reason}
    print(json.dumps(result))
```
