```python
import json
from itertools import product
from math import gcd, isqrt, prod

from sympy import Matrix, Rational, diag, eye, isprime


WITNESS = """{"p": 3, "k": 0, "d": 2, "gram": [[9, -3, 0], [-3, 2, 0], [0, 0, 2]], "test": "dimension", "q": null, "lattice": 1, "classical_summands": [0, 0]}"""

WEIGHTS = (1, 1, 2)
H = diag(*WEIGHTS)


def norm(v):
    return sum(w * x * x for w, x in zip(WEIGHTS, v))


def embeddings(G):
    """All integral B with B.T * H * B = G, by bounded column enumeration."""
    shells = []
    for n in G.diagonal():
        bounds = [isqrt(int(n) // w) for w in WEIGHTS]
        box = product(*(range(-b, b + 1) for b in bounds))
        shells.append([v for v in box if norm(v) == n])
    for cols in product(*shells):
        B = Matrix(cols).T
        if B.T * H * B == G:
            yield B


def move_plane(a, U, p):
    # A plane is the kernel of a row, up to nonzero scalar modulo p.
    row = [int(x) % p for x in Matrix([a]) * U]
    scale = pow(next(x for x in row if x), -1, p)
    return tuple(x * scale % p for x in row)


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def character(U, primes):
    h = U.det() * U
    a = Rational(1)
    I = eye(3)
    for i in range(3):
        # Reflect h*e_i onto e_i, preserving the previously fixed columns.
        v = h[:, i] - I[:, i]
        s = (v.T * H * v)[0]
        if s:
            a *= s / 2  # Q(v), not the Gram norm
            h -= 2 * v * (v.T * H * h) / s
    if h != I:
        raise ArithmeticError("Incomplete rational reflection decomposition")
    num, den = map(int, a.as_numer_denom())
    parity = sum(valuation(num, r) - valuation(den, r) for r in primes)
    return -1 if parity % 2 else 1


def modular_curve_genus(N):
    # Gamma_0(N) cosets are primitive bottom rows modulo unit scalars.
    units = [u for u in range(N) if gcd(u, N) == 1]

    def canonical(c, d):
        return min((u * c % N, u * d % N) for u in units)

    rows = {canonical(c, d) for c, d in product(range(N), repeat=2)
            if gcd(gcd(c, d), N) == 1}

    def cycles(action):
        unseen = rows.copy()
        count = 0
        while unseen:
            row = next(iter(unseen))
            while row in unseen:
                unseen.remove(row)
                row = canonical(*action(*row))
            count += 1
        return count

    # Branch permutations over the two elliptic points and the cusp.
    s = cycles(lambda c, d: (d, -c))
    st = cycles(lambda c, d: (d, d - c))
    t = cycles(lambda c, d: (c, c + d))
    twice_genus = 2 + len(rows) - s - st - t  # Riemann-Hurwitz
    if twice_genus < 0 or twice_genus % 2:
        raise ArithmeticError("Invalid modular curve Euler characteristic")
    return twice_genus // 2


def classical_dimension(N, m, signs):
    if N % m or prod(signs) != N:
        raise ValueError("Invalid level data")
    # Every specified oldform is in S_2(Gamma_0(N)). If its required sign
    # space there is zero, no newness or degeneracy-map assumptions are needed.
    genus = modular_curve_genus(N)
    if genus == 0:
        return 0  # Weight-two cusp forms are holomorphic differentials.

    F = Matrix([[0, -1], [N, 0]])
    A = eye(2)
    for Q in signs:
        R = N // Q
        u = pow(Q, -1, R) if R > 1 else 0
        b = (Q * u - 1) // R
        A *= Matrix([[Q, b], [N, Q * u]])  # determinant Q
    gamma = A * F.inv()
    if (gamma.det() != 1 or any(x.is_integer is not True for x in gamma)
            or gamma[1, 0] % N):
        raise ArithmeticError("Atkin-Lehner product did not give Fricke")

    # F fixes tau with tau^2 = -1/N in the upper half-plane. Its stabilizer
    # in Gamma_0(N) has d=a, c=-Nb, hence a^2+Nb^2=1: only +/-I for N>1.
    # Thus F'(tau) is also the derivative on the curve. A nonzero genus-one
    # differential is nowhere zero, so its pullback eigenvalue is F'(tau).
    tau_squared = Rational(-1, N)
    derivative = 1 / (N * tau_squared)
    if N > 1 and genus == 1 and prod(signs.values()) != derivative:
        return 0
    raise NotImplementedError("The zero-space certificate does not cover this level and sign")


def check(w):
    p, k, d = w["p"], w["k"], w["d"]
    if w["test"] != "dimension" or k != 0:
        raise NotImplementedError("This checker handles degree-zero dimension witnesses")
    if p == 2 or not isprime(p) or d not in (1, 2, p, 2 * p):
        return False, "The parameters are outside the conjecture."
    G = Matrix(w["gram"])
    if (G.shape != (3, 3) or G != G.T or any(x.is_integer is not True for x in G)
            or G.det() != 2 * p * p or any(G[:i, :i].det() <= 0 for i in (1, 2, 3))):
        return False, "The Gram matrix fails the genus-5 integral determinant or positivity condition."

    # Every genus member has a unique integral index-p parent: put a lift of
    # the mod-p radical last in a basis. The leading binary minor is a unit,
    # so expansion of det modulo p^2 forces the last norm to be 0 mod p^2.
    # Divide that vector by p; any integral index-p parent must use this same
    # radical line. Its determinant is 2. In ranks 3 and 2 the open ball of
    # radius sqrt(2) has volume > 2^rank * sqrt(2), so Minkowski supplies a
    # norm-one vector, which splits off integrally. Thus the parent is H.
    B = next(embeddings(G), None)
    if B is None:
        return False, "The Gram lattice has no embedding in the required determinant-two parent."

    # det(B) = +/-p, so away from p the lattice equals its parent, including
    # at 2. At p its reduction maps onto a plane, pulling back the plane form.
    lines = [v for v in product(range(p), repeat=3)
             if next((x for x in v if x), 0) == 1]
    a0, = (a for a in lines if all(x % p == 0 for x in Matrix([a]) * B))
    isotropic = [v for v in lines if norm(v) % p == 0]
    planes = {a for a in lines
              if all(sum(x * y for x, y in zip(a, v)) % p for v in isotropic)}
    if a0 not in planes:
        return False, "The Gram lattice does not have a rank-two anisotropic quotient modulo p."

    # Certify local equivalence to the witness for every candidate plane.
    # A reflection of p-unit norm preserves the p-adic parent; its denominator
    # can be dropped when computing its projective action modulo p.
    reached = {a0}
    for v in lines:
        s = norm(v)
        if s % p:
            col = Matrix(v)
            reached.add(move_plane(a0, s * eye(3) - 2 * col * col.T * H, p))
    if reached != planes:
        raise ArithmeticError("The local isometries did not certify the candidate genus")

    # Global isometries extend to the unique parent. Each plane orbit gives
    # one degree-zero parameter exactly when its stabilizer character is trivial.
    primes = [r for r in (2, p) if d % r == 0]
    group = [(U, character(U, primes)) for U in embeddings(H)]
    lattice = 0
    remaining = planes.copy()
    while remaining:
        a = min(remaining)
        images = [(move_plane(a, U, p), sign) for U, sign in group]
        lattice += int(all(sign == 1 for b, sign in images if b == a))
        remaining.difference_update(b for b, sign in images)
    lattice -= int(d == 1)

    sign2 = 1 if d % 2 == 0 else -1
    signp = -1 if d % p == 0 else 1
    small = classical_dimension(4, 2, {4: sign2})
    large = classical_dimension(4 * p**2, 2 * p**2, {4: sign2, p**2: signp})
    return (lattice != small + large,
            f"The lattice dimension is {lattice}, while the classical dimensions sum to "
            f"{small} + {large} = {small + large}.")


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
