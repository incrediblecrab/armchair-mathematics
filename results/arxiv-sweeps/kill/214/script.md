```python
import time

DEADLINE = time.monotonic() + 870

import json
from fractions import Fraction
from math import comb


class DeadlineReached(Exception):
    pass


def timed(iterable):
    for item in iterable:
        if time.monotonic() >= DEADLINE:
            raise DeadlineReached
        yield item


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unit(size, i):
    return (0,) * i + (1,) + (0,) * (size - i - 1)


def sigma(v):
    # Coordinates are (x,y,z_1,...,z_d,u,h), with height h.
    return (v[-2] - v[0],) + v[1:]


def rank(rows):
    a = [list(map(Fraction, row)) for row in timed(rows)]
    if not a:
        return 0
    r = 0
    for j in timed(range(len(a[0]))):
        pivot = next((i for i in timed(range(r, len(a))) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in timed(range(r + 1, len(a))):
            if a[i][j]:
                c = a[i][j] / a[r][j]
                a[i] = [x - c * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def coeff(poly, i):
    return poly[i] if 0 <= i < len(poly) else 0


def trim(poly):
    end = max((i for i in timed(range(len(poly))) if poly[i]), default=0)
    return poly[:end + 1]


def geometry(w, D):
    d = len(w) + 1
    zero = (0,) * d
    simplex = [zero] + [unit(d, j) for j in range(d - 1)] + [w + (D,)]
    square = [(x, y) + zero + (1, 1) for x in (0, 1) for y in (0, 1)]
    vertices = [(0, 0) + z + (0, 1) for z in simplex] + square

    # Integral u is 0 or 1. In the simplex layer, fix z_d=s.
    # The first d-1 coordinates equal low plus nonnegative integers
    # whose sum is at most slack; at dilation one slack never exceeds 1.
    points = set(square)
    for s in timed(range(D + 1)):
        low = tuple((a * s + D - 1) // D for a in w)
        slack = (D - s - sum(D * b - a * s for a, b in zip(w, low))) // D
        if slack < 0:
            continue
        require(slack <= 1, "invalid unit-simplex slice")
        points.add((0, 0) + low + (s, 0, 1))
        if slack == 1:
            for j in timed(range(d - 1)):
                z = low[:j] + (low[j] + 1,) + low[j + 1:]
                points.add((0, 0) + z + (s, 0, 1))
    return vertices, points


def fast_polynomials(w, D):
    # In the simplex cone's half-open fundamental parallelepiped,
    # z_d=s fixes the apex coefficient s/D. The e_i coefficients have
    # numerators (-w_i*s) mod D; the origin ray rounds the height up.
    H = [0] * (len(w) + 2)
    for s in timed(range(D)):
        numerator = s + sum((-a * s) % D for a in w)
        H[(numerator + D - 1) // D] += 1

    # The join convolves the simplex counts with (u+1)^2 for P, and
    # with (u+1) at even u only for R. Thus A=(1+t)H and
    # B=(1+t^2)H/(1+t), with one negative eigendirection.
    A = trim([coeff(H, i) + coeff(H, i - 1) for i in range(len(H) + 1)])
    quotient = []
    last = 0
    for i in timed(range(len(H) + 2)):
        last = coeff(H, i) + coeff(H, i - 2) - last
        quotient.append(last)
    if quotient.pop() != 0:
        return A, None
    return A, trim(quotient)


def minimal_by_deletions(vertices, points):
    # Strict reading: exclude ALL proper full-dimensional invariant
    # lattice subpolytopes with the same geometric fixed section, whether
    # or not they are counterexamples, allowing all lattice points as vertices.
    def mark(v):
        return tuple(a + b for a, b in zip(v, sigma(v)))

    marks = {mark(v) for v in timed(vertices)}
    # Projection (I+sigma)/2 maps any invariant hull onto its fixed
    # section. Here the distinct projected vertices are affinely independent
    # (their doubled heights are all 2), hence each is extreme. A deletion
    # hull retains the section iff its generators still attain every mark.
    require(rank(marks) == len(marks), "fixed section is not the expected simplex")
    pending = set(vertices)
    for v in timed(vertices):
        if v not in pending:
            continue
        orbit = {v, sigma(v)}
        pending.difference_update(orbit)
        rest = points - orbit
        if marks <= {mark(z) for z in timed(rest)} and rank(rest) == len(v):
            return False
    # Every proper invariant subpolytope omits an entire vertex orbit.
    return True


def multiply_prefix(seq, sign, power):
    for _ in timed(range(power)):
        seq = [seq[0]] + [seq[i] + sign * seq[i - 1]
                          for i in timed(range(1, len(seq)))]
    return seq


def verify(vertices, points, claimed_A, claimed_B, degree):
    # Independent verifier: recover the layers from the witness, count
    # dilates by inequalities, and prove minimality by forced faces.
    V = set(vertices)
    N = len(vertices[0])
    n, d = N - 1, N - 4
    basis = [unit(N, j) for j in range(N)]
    require(V <= points and all(len(v) == N and v[-1] == 1 and
                                all(type(x) is int for x in v)
                                for v in timed(points)), "invalid lattice data")
    require(rank(V) == N and basis[-1][-1] == 1, "dimension or height failure")
    require(all(sigma(sigma(e)) == e and sigma(e)[-1] == e[-1] for e in basis)
            and {sigma(v) for v in V} == V, "involution failure")
    q = rank(tuple(a - b for a, b in zip(sigma(e), e)) for e in basis)
    p = N - q
    require(q == 1, "unexpected involution rank")

    base = {v for v in V if v[-2] == 0}
    top = {v for v in V if v[-2] == 1}
    zero = (0,) * d
    require(base | top == V and all(v[:2] == (0, 0) for v in base)
            and {v[:2] for v in top} == {(0, 0), (0, 1), (1, 0), (1, 1)}
            and all(v[2:-2] == zero for v in top), "invalid join layers")
    Z = {v[2:-2] for v in base}
    tips = [z for z in Z if z[-1] != 0]
    require(len(tips) == 1 and tips[0][-1] > 0 and
            Z - set(tips) == {zero} | {unit(d, j) for j in range(d - 1)},
            "invalid simplex coordinates")
    w, D = tips[0][:-1], tips[0][-1]

    # R is the hull of the vertex averages, so it has denominator dividing
    # 2 and dimension at most p-1. Ehrhart's theorem makes its counts
    # polynomial on each parity, of degree <= p-1, including k=0.
    # For k>=N the B coefficient uses no negative count indices, so it
    # too is polynomial on each parity. Testing p zeros of each parity
    # starting there proves the ENTIRE tail vanishes, not just a prefix.
    K = N + 2 * p - 1
    simplex_counts = []
    sw = sum(w)
    for m in timed(range(K + 1)):
        total = 0
        for s in timed(range(m * D + 1)):
            # z_i >= ceil(w_i*s/D), sum z_i <= m + (sum(w)-1)*s/D.
            room = m + ((sw - 1) * s) // D - sum((a * s + D - 1) // D for a in w)
            if room >= 0:
                total += comb(room + d - 1, d - 1)
        simplex_counts.append(total)

    whole, fixed = [], []
    for k in timed(range(K + 1)):
        c = f = 0
        for u in timed(range(k + 1)):
            ways = simplex_counts[k - u]
            c += ways * (u + 1) ** 2
            if u % 2 == 0:  # 2x=u, while y ranges from 0 through u.
                f += ways * (u + 1)
        whole.append(c)
        fixed.append(f)
    require(whole[0] == fixed[0] == 1, "wrong dilation-zero convention")
    A = multiply_prefix(whole, -1, N)
    B = multiply_prefix(multiply_prefix(fixed, -1, p), 1, q)
    # P is integral, so its order-N difference is zero for k>=N.
    require(not any(A[N:]) and not any(B[N:]), "polynomial tail not certified")
    A, B = trim(A), trim(B)
    require(A == claimed_A and B == claimed_B and abs(coeff(B, degree)) > coeff(A, degree),
            "direct coefficient check failed")
    require((whole[1], sum(A), coeff(A, 2)) != (n + 2, 4, 0),
            "no discrepancy with the proposed conclusion")

    # Check every enumerated point against the actual inequalities;
    # the independent cardinality then certifies completeness.
    for v in timed(points):
        x, y = v[:2]
        s, u = v[-3:-1]
        gaps = [D * z - a * s for z, a in zip(v[2:-3], w)]
        require(0 <= x <= u <= 1 and 0 <= y <= u and s >= 0 and
                min(gaps) >= 0 and s + sum(gaps) <= D * (1 - u),
                "enumerated point outside the polytope")
    require(len(points) == whole[1], "incomplete lattice-point enumeration")

    # Every bottom vertex belongs to R and is extreme in the simplex
    # face u=0. At u=1,y=b the fixed midpoint must belong to any subpolytope
    # retaining R. A convex representation there uses only lattice points
    # on that edge, and needs BOTH endpoints to obtain x=1/2.
    require(rank(base) == len(base) and all(sigma(v) == v for v in base),
            "bottom vertices not forced")
    forced = set(base)
    for b in (0, 1):
        edge = {v for v in timed(points) if v[-2] == 1 and v[1] == b}
        require(len(edge) == 2 and {v[0] for v in edge} == {0, 1}
                and {sigma(v) for v in edge} == edge, "top endpoints not forced")
        forced.update(edge)
    require(forced == V, "minimality not independently certified")

    return {
        "n": n, "ambient_lattice": f"Z^{N}",
        "coordinates": ["x", "y"] + [f"z{j + 1}" for j in range(d)] + ["u", "h"],
        "height": "h", "sigma": "(x,y,z,u,h) -> (u-x,y,z,u,h)",
        "vertices": sorted(V), "nonvertex_lattice_points": sorted(points - V),
        "p": p, "q": q, "lattice_point_count": whole[1], "normalized_volume": sum(A),
        "A_low_to_high": A, "B_low_to_high": B, "violating_degree": degree,
    }


def main():
    completed = []
    witness = None
    expired = False

    def checked():
        if not completed:
            return "No complete cases."
        return ("Completed square-at-u=1 joins with simplex "
                "conv(0,e_1,...,e_{d-1},apex) at u=0 and reflection x -> u-x: "
                + "; ".join(completed) + "; no other cases.")

    try:
        # First the suggested example, then its one-step lattice pyramid:
        # this also checks dimension 14 beyond the reported dimension 13.
        for extra in timed((0, 1)):
            w, D = (13,) * 8 + (10,) + (0,) * extra, 14
            V, E = geometry(w, D)
            n = len(V[0]) - 1
            A, B = fast_polynomials(w, D)
            if B is not None and (len(E), sum(A), coeff(A, 2)) != (n + 2, 4, 0):
                i = next((j for j in timed(range(max(len(A), len(B))))
                          if abs(coeff(B, j)) > coeff(A, j)), None)
                if i is not None and minimal_by_deletions(V, E):
                    verified = verify(V, E, A, B, i)
                    if witness is None:
                        witness = verified
            completed.append(f"n={n}, d={len(w) + 1}, apex={w + (D,)}")
    except DeadlineReached:
        expired = True
    except Exception as exc:
        return {"status": "error", "checked": checked(), "witness": None,
                "note": f"Exact computation failed: {type(exc).__name__}: {exc}."}

    if witness is not None:
        note = (f"Every vertex is forced by the fixed section, yet this minimal "
                f"counterexample has {witness['lattice_point_count']} lattice points, "
                f"normalized volume {witness['normalized_volume']}, and quadratic "
                f"coefficient {coeff(witness['A_low_to_high'], 2)}.")
    elif expired:
        note = "The time budget expired without a verified witness in the completed cases."
    else:
        note = "No refutation occurred in the stated cases."
    return {"status": "counterexample" if witness is not None else "none_found",
            "checked": checked(), "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
