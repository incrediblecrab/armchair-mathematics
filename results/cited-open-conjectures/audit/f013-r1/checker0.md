```python
from itertools import product
import sympy as sp


def integral(matrix):
    return all(x.is_integer is True for x in matrix)


def columns(matrix):
    return {tuple(matrix.col(j)) for j in range(matrix.cols)}


def polynomial_count_series(expr, k, t):
    # (t d/dt)^j applied to 1/(1-t) counts k^j at every degree k.
    p = sp.Poly(expr, k)
    series = sp.S.Zero
    powers = 1 / (1 - t)
    for j in range(p.degree() + 1):
        series += p.nth(j) * powers
        powers = t * sp.diff(powers, t)
    return sp.factor(series)


def undecided(reason):
    print("Reason:", reason)
    return "UNDECIDED"


def audit():
    t, k = sp.symbols("t k")
    q = sp.Matrix([1] * 9 + [4] * 3 + [6] * 3 + [10, 13])
    N, Q = q.rows, int(sum(q))
    r, n = N - 1, 3 + N - 1

    B = sp.Matrix([[1, 0, 0], [1, 2, 0], [1, 0, 2]])
    # L occupies two of the eight residue classes modulo 2, so has index 4.
    basis_L = abs(B.det()) == 4 and all(
        len({x % 2 for x in B.col(j)}) == 1 for j in range(3)
    )
    change = q.row_join(sp.eye(N)[:, 1:])
    print("L basis valid:", basis_L, "index:", abs(B.det()))
    print("q:", tuple(q), "sum:", Q, "det[q,e2,...,eN]:", change.det())
    if not basis_L or abs(change.det()) != 1:
        return undecided("Could not certify the stated lattice bases.")

    V = change.inv()[1:, :]  # Quotient coordinates of all images of e_i.
    if not integral(V) or V * q != sp.zeros(r, 1) or V[:, 1:] != sp.eye(r):
        return undecided("Quotient coordinates failed their defining relations.")
    W = V.col_join(sp.ones(1, N))  # Homogenized simplex generators.
    corners = sp.Matrix.hstack(*(sp.Matrix(c) for c in product((-1, 1), repeat=3)))
    C = B.inv() * corners
    A = sp.Matrix.vstack(C, sp.zeros(r, C.cols), sp.ones(1, C.cols))
    P = A.row_join(sp.zeros(3, N).col_join(W))

    I = sp.eye(n + 1)
    block = B.inv() * sp.diag(-1, 1, 1) * B
    sigma = sp.diag(block, sp.eye(r + 1))
    G = (I, sigma)
    group_ok = sigma != I and sigma * sigma == I and all(
        integral(g) and abs(g.det()) == 1 for g in G
    )
    height_ok = all(g[-1, :] == I[-1, :] for g in G)
    lattice_ok = integral(P) and P[-1, :] == sp.ones(1, P.cols)
    generators = columns(P)
    invariance = [columns(g * P) == generators for g in G]
    dims = (A.rank() - 1, W.rank() - 1, P.rank() - 1)
    print("sigma:", block.tolist(), "direct sum with identity of size", r + 1)
    print("Order-two subgroup of GL(Z):", group_ok, "determinants:", [g.det() for g in G])
    print("Height preserved:", height_ok, "height-one lattice generators:", lattice_ok)
    print("Generator sets preserved (e,sigma):", invariance, "dimensions (C,S,P):", dims)
    if not (group_ok and height_ok and lattice_ok and all(invariance)):
        return "DOES-NOT-REFUTE"
    if dims != (3, r, n):
        return undecided("The computed affine dimensions do not certify the proposed free sum.")

    p0 = I[:, -1]
    weights = (sp.ones(C.cols, 1) / (2 * C.cols)).col_join(q / (2 * Q))
    # A proper supporting face cannot contain a strictly positive combination
    # of all generators: equality would force every generator into that face.
    interior = all(w > 0 for w in weights) and sum(weights) == 1 and P * weights == p0
    fixed = all(g * p0 == p0 for g in G)
    print("Point:", tuple(p0), "integral:", integral(p0), "fixed by G:", fixed)
    print("Convex weights:", tuple(weights), "relative interior certified:", interior)
    if not (integral(p0) and fixed and interior):
        return undecided("The proposed fixed interior lattice point was not certified.")

    # Enumerate lattice points in W[0,1)^N. Distinct points there represent
    # distinct cosets modulo W Z^N; |det W| points therefore exhaust the box.
    box = set()
    for j in range(Q):
        residues = (j * q).applyfunc(lambda x: x % Q)
        point = W * residues / Q
        if not integral(point):
            return undecided("A proposed simplex box representative is not integral.")
        box.add(tuple(point))
    index = abs(W.det())
    print("Simplex cone index:", index, "distinct lattice points in box:", len(box))
    if len(box) != index:
        return undecided("Simplex box enumeration is incomplete.")

    # Taking floors in cone coordinates decomposes each cone lattice point
    # uniquely into a box point plus nonnegative multiples of the N height-one rays.
    box_poly = sum(t ** point[-1] for point in box)
    es_S = box_poly / (1 - t) ** N
    print(f"ES_S = ({box_poly})/(1-t)^{N}")

    # In [-k,k] the two parity classes have sizes k and k+1. For sigma,
    # x=0 forces y,z even, giving (2j+1)^2 points for k=2j and k=2j+1.
    cube_e = polynomial_count_series(k**3 + (k + 1)**3, k, t)
    even_series = polynomial_count_series((2*k + 1)**2, k, t)
    cube_s = sp.factor((1 + t) * even_series.subs(t, t**2))

    # In dP a cube coordinate u needs a share of at least a=||u||_infinity
    # of the dilation. Since 0 lies in S, the possible simplex coordinates
    # are exactly (d-a)S for a<=d. The share a is integral on L, so the
    # fixed cube shell series is (1-t) times the fixed cube ball series.
    E = [(1 - t) * balls * es_S for balls in (cube_e, cube_s)]
    dets = [sp.factor((I - t*g).det()) for g in G]
    H = [sp.cancel(D * F) for D, F in zip(dets, E)]
    h = sp.cancel((1 - t) ** (dims[2] + 1) * E[0])
    print("EES(g) = (1-t) * fixed_cube_ball_series(g) * ES_S")
    for name, balls, D, value in zip(("e", "sigma"), (cube_e, cube_s), dets, H):
        print(f"{name}: fixed_cube_ball_series={balls}, det(I-t*g)={D}, H*(g)={value}")
    print("Ordinary h*:", h)
    if any(F.subs(t, 0) != 1 for F in E) or h != H[0] or not h.is_polynomial(t):
        return undecided("Ehrhart normalization or the identity-character check failed.")

    # These are reduced rational functions, so polynomiality is an all-degree test.
    polynomial = all(not value.as_numer_denom()[1].has(t) for value in H)
    print("H* polynomial:", polynomial)
    if not polynomial:
        return "DOES-NOT-REFUTE"

    hp, he, hs = [sp.Poly(f, t, domain=sp.QQ) for f in (h, *H)]
    last = max(p.degree() for p in (hp, he, hs))
    effective, witnesses = True, []
    print("m  h*_m  H*_m(e)  H*_m(sigma)  trivial_mult  sign_mult")
    for m in range(last + 1):
        ordinary, a, b = hp.nth(m), he.nth(m), hs.nth(m)
        # The complete irreducible character list of C2 is (1,1), (1,-1).
        trivial, sign = sp.S.Half * (a + b), sp.S.Half * (a - b)
        print(m, ordinary, a, b, trivial, sign, sep="  ")
        if not all(x.is_integer is True and x >= 0 for x in (trivial, sign)):
            effective = False
        if ordinary > 0 and trivial == 0:
            witnesses.append(m)
    print("All higher coefficients vanish. Effective:", effective)
    print("Degrees with positive h* and zero trivial multiplicity:", witnesses)
    return "REFUTES" if effective and witnesses else "DOES-NOT-REFUTE"


if __name__ == "__main__":
    print("VERDICT:", audit())
```
