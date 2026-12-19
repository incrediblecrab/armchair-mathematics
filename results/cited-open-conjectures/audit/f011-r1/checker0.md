```python
from itertools import product
from math import comb, gcd

import sympy as s


t = s.symbols("t")


def integral(entries):
    return all(x.is_integer is True for x in entries)


def columns(A):
    return {tuple(A[:, j]) for j in range(A.cols)}


def undecided(reason):
    print(reason)
    print("VERDICT: UNDECIDED")


def cube_series(action):
    free = list(action.diagonal()).count(1)

    def fixed_count(m):
        even = 2 * (m // 2) + 1
        odd = 2 * m + 1 - even
        # A negated coordinate must be zero, forcing every coordinate even.
        return even**free + (odd**free if free == action.rows else 0)

    # On each parity of m the count is polynomial of degree at most free.
    # Multiplication by (1-t^2)^k takes kth differences on each parity,
    # so every numerator coefficient from degree 2*k onwards is zero.
    k = free + 1
    numerator = sum(
        t**m * sum((-1)**j * comb(k, j) * fixed_count(m - 2*j)
                   for j in range(m // 2 + 1))
        for m in range(2*k)
    )
    return s.factor(numerator / (1 - t**2)**k)


def audit():
    w = (1,) * 30 + (2, 8)
    W, k = sum(w), len(w) - 1
    # Since w[0] = 1, the last k standard vectors give a quotient basis.
    Q = (-s.Matrix(w[1:])).row_join(s.eye(k))
    L = Q.col_join(s.ones(1, Q.cols))
    index = abs(L.det())

    B = s.Matrix([[1, 0, 0], [1, 2, 0], [1, 0, 2]])
    E = s.Matrix.hstack(*(s.Matrix(v) for v in product((-1, 1), repeat=3)))
    D = s.diag(-1, 1, 1)
    V = s.diag(B.inv() * E, Q).col_join(s.ones(1, E.cols + Q.cols))
    T = s.diag(B.inv() * D * B, s.eye(k), 1)
    d = 3 + k
    I = s.eye(d + 1)
    origin = I[:, -1]  # (0,1) in the height-one slice
    dimension = V.rank() - 1

    # A strictly positive convex combination of all generating points
    # cannot lie on a proper supporting face.
    weights = s.Matrix([s.Rational(1, 2*E.cols)] * E.cols
                       + [s.Rational(a, 2*W) for a in w])
    checks = {
        # The defining parity condition allows 2 of the 8 residues mod 2.
        "B is a basis of N": abs(B.det()) == 4 and all(
            len({x % 2 for x in B[:, j]}) == 1 for j in range(B.cols)),
        "Q coordinates realize the lattice quotient": (
            w[0] == gcd(*w) == 1 and Q[:, 1:] == s.eye(k)
            and Q * s.Matrix(w) == s.zeros(k, 1)),
        "Q is a full-dimensional simplex": index != 0,
        "P is lattice and at height one": (
            integral(V) and V[-1, :] == s.ones(1, V.cols)),
        "P has full affine dimension": dimension == d,
        "integral C2 action": integral(T) and T != I and T*T == I,
        "height projection is invariant": T[-1, :] == I[-1, :],
        "P is invariant": columns(T * V) == columns(V),
        "origin at height one is interior": (
            dimension == d and all(a > 0 for a in weights)
            and V * weights == origin),
        "interior point is lattice and G-fixed": (
            integral(origin) and T * origin == origin),
    }
    print(f"[Z^3:N]={abs(B.det())}, gcd(w)={gcd(*w)}, rank(K)={k}, "
          f"simplex lift index={index}, dim(P)={dimension}")
    for label, ok in checks.items():
        print(f"{label}: {ok}")
    if not all(checks.values()):
        return undecided("The geometric or group-action certificate failed.")

    # Enumerate the half-open fundamental box of the cone over Q.
    # L*w/W is the unit height vector; taking fractional parts of b*w/W
    # therefore gives box coordinates of lattice points. The determinant
    # certifies completeness once we have that many distinct lattice points.
    box = [
        tuple(s.Rational(1, W) * L * s.Matrix([(b*a) % W for a in w]))
        for b in range(W)
    ]
    if not (len(box) == len(set(box)) == index and all(map(integral, box))):
        return undecided("The fundamental-box enumeration was not certified.")
    qnum = sum(t**p[-1] for p in box)
    # Every cone lattice point is a box point plus a unique nonnegative
    # integer combination of the height-one columns of L.
    ehr_Q = qnum / (1 - t)**L.cols
    print("h*_Q(t) =", qnum)

    ehr, phi = [], []
    for name, action in (("1", s.eye(3)), ("sigma", D)):
        cube = cube_series(action)
        # In the free sum, u consumes exactly r=||u||_infinity units of
        # dilation, leaving (m-r)Q for the K coordinate. Here r is integral.
        # Thus (1-t)*cube counts fixed cube shells; all of K is fixed.
        ehr.append((1 - t) * cube * ehr_Q)
        det_M = (s.eye(3) - t*action).det() * (1 - t)**k
        phi.append(s.cancel((1 - t) * det_M * ehr[-1]))
        print(f"g={name}: fixed cube series={cube}, det(I-t*rho(g))={det_M}")

    h = s.cancel((1 - t)**(d + 1) * ehr[0])
    if not h.is_polynomial(t) or s.cancel(h - phi[0]) != 0:
        return undecided("The ordinary Ehrhart numerator failed its identity check.")
    hp = s.Poly(h, t, domain=s.QQ)
    if hp.degree() > d:
        return undecided("The ordinary Ehrhart numerator exceeds the dimension bound.")
    print("h*_i > 0 for every 0 <= i <= d:", all(hp.nth(i) > 0 for i in range(d+1)))

    # The two character evaluations separate R(C2), so this checks the
    # entire series for polynomiality, not just coefficients through d.
    polynomial = [f.is_polynomial(t) for f in phi]
    print("Polynomial evaluations at (1, sigma):", polynomial)
    if not all(polynomial):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    identity, sigma = (s.Poly(f, t, domain=s.QQ) for f in phi)
    witnesses = []
    print("i h*_i phi_i(1) phi_i(sigma) mult(trivial) mult(sign)")
    for i in range(max(d, identity.degree(), sigma.degree()) + 1):
        x, y = identity.nth(i), sigma.nth(i)
        trivial, sign = s.Rational(x + y, 2), s.Rational(x - y, 2)
        print(i, hp.nth(i), x, y, trivial, sign)
        if not integral((trivial, sign)):
            return undecided("A coefficient did not belong to the representation ring.")
        if i <= d and hp.nth(i) > 0 and trivial == 0:
            witnesses.append(i)

    print("Indices with positive h*_i and exactly zero trivial multiplicity:", witnesses)
    print("VERDICT: REFUTES" if witnesses else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    audit()
```
