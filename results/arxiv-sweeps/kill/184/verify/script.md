```python
import json
import sys
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

from sympy import Matrix, Poly, QQ, Rational, diag, eye, isprime, symbols, zeros


# The mathematical input from the supplied JSON. Alternatively, pass --stdin
# to read the entire original JSON; none of its asserted results are used.
WITNESS = r'''{
  "p": 3, "k": 0, "d": 2,
  "gram": [[9,-3,-3],[-3,3,1],[-3,1,5]],
  "basis_columns_in_diag_1_2_4": [[3,0,0],[-1,1,0],[-1,0,1]],
  "F": "Set F(L)=1 on the displayed representative, extend on its orbit by the specified spinor character, and set it to zero on all other orbits; the stabilizer is {I,-I}."
}'''

D = diag(1, 2, 4)
DIAGONAL = (1, 2, 4)
X = symbols("X")
ONE = Poly(1, X, domain=QQ)


class InvalidWitness(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidWitness(reason)


def cp(A):
    return Poly(A.charpoly(X).as_expr(), X, domain=QQ) if A.rows else ONE


def lines(p):
    for j in range(3):
        for tail in product(range(p), repeat=2 - j):
            yield (0,) * j + (1,) + tail


def dot(u, v):
    return sum(a * b * c for a, b, c in zip(u, DIAGONAL, v))


def pull(ell, C, p):
    # Covector of the inverse image of the plane; scalar factors are immaterial.
    v = [sum(ell[i] * int(C[i, j]) for i in range(3)) % p for j in range(3)]
    a = pow(next(x for x in v if x), -1, p)
    return tuple(x * a % p for x in v)


def spin(g, p):
    det = g.det()
    assert det in (-1, 1) and g.T * D * g == D
    h = det * g
    a = Rational(1)
    for j in range(3):
        v = h[:, j] - eye(3)[:, j]
        n = (v.T * D * v)[0]
        if n:
            a *= n / 2
            h -= v * (2 * v.T * D * h / n)
    assert h == eye(3)
    signs = []
    for r in (2, p):
        t = int(a.p * a.q)  # Difference and sum of valuations agree mod 2.
        s = 1
        while t % r == 0:
            s = -s
            t //= r
        signs.append(s)
    return tuple(signs)


def chi(d, p, signs):
    return (signs[0] if d % 2 == 0 else 1) * (signs[1] if d % p == 0 else 1)


def shell(n):
    for x in range(-isqrt(n), isqrt(n) + 1):
        b = isqrt((n - x*x) // 2)
        for y in range(-b, b + 1):
            t = n - x*x - 2*y*y
            z = isqrt(t // 4)
            if 4*z*z == t:
                yield (x, y, z)
                if z:
                    yield (x, y, -z)


def neighbours(q, p):
    shells = [list(shell(q*q*m)) for m in DIAGONAL]
    result = []
    for u in lines(q):
        n = dot(u, u)
        if n % q:
            continue
        j = next(i for i in range(3) if u[i])
        x = list(u)
        x[j] += q * ((-(n // q) * pow(2 * DIAGONAL[j] * u[j], -1, q)) % q)
        assert dot(x, x) % (q*q) == 0
        inv = pow(x[j], -1, q)

        # The neighbour is E' = {y in E : <y,x>=0 mod q} + Z*x/q.
        def in_scaled_neighbour(v):
            m = v[j] * inv % q
            w = tuple(b - m*c for b, c in zip(v, x))
            return all(b % q == 0 for b in w) and dot(w, x) % (q*q) == 0

        cols = []
        for candidates in shells:
            col = next(v for v in candidates
                       if in_scaled_neighbour(v) and all(dot(v, w) == 0 for w in cols))
            cols.append(col)
        C = Matrix.hstack(*(Matrix(v) for v in cols))
        assert C.T * D * C == q*q*D and abs(C.det()) == q**3
        result.append((C, spin(C / q, p)))
    assert len(result) == q + 1
    return result


def lattice_spaces(w, qs):
    p, d0 = w["p"], w["d"]
    G = Matrix(w["gram"])
    B = Matrix(w["basis_columns_in_diag_1_2_4"]).T
    require(B.shape == G.shape == (3, 3) and all(x.is_Integer for x in B),
            "The supplied columns are not an integral ternary basis.")
    require(abs(B.det()) == p and G == B.T * D * B and G.det() == 8*p*p,
            "The supplied columns do not realize the claimed Gram matrix and index.")

    # Completeness of this genus enumeration:
    # Each L has a canonical index-p integral overlattice E, obtained by
    # adjoining 1/p times the preimage of rad(L/pL). At p, splitting off the
    # unimodular binary block leaves a unary block of valuation two.
    # E has determinant 8 and rank one mod 2. Every such positive ternary E
    # is diag(1,2,4): for successive shortest projected basis vectors, the
    # squared Gram-Schmidt lengths a,b,c satisfy b>=3a/4, c>=3b/4 by size
    # reduction, so 8=abc implies a<=2. An even-norm vector pairs evenly
    # with E (a symmetric rank-one matrix mod 2 is vv^T). Thus if a=2 it
    # splits off; its binary complement of determinant 4 has minimum 2 by
    # binary reduction, and splits again, contradicting rank one mod 2.
    # A norm-one vector therefore splits off, leaving twice a binary form
    # of determinant 2, which has minimum 1 and splits as diag(1,2).
    #
    # Inside E the desired L are inverse images of split nondegenerate
    # planes mod p. All are locally equivalent: away from p they equal E,
    # and at p the finite-field plane isometries extend by Witt's theorem
    # and lift since E is unimodular and p is odd.
    pts = list(lines(p))
    isotropic = [v for v in pts if dot(v, v) % p == 0]
    planes = [l for l in pts if sum(sum(a*b for a, b in zip(l, v)) % p == 0
                                    for v in isotropic) == 2]
    displayed = [l for l in planes if all(
        sum(l[i]*B[i, j] for i in range(3)) % p == 0 for j in range(3))]
    require(len(displayed) == 1, "The displayed lattice does not have a split binary quotient.")
    ell0 = displayed[0]

    # Every isometry extends to the canonical E; its integral orthogonal
    # group consists of sign changes, by successively fixing shortest lines.
    autos = [diag(*s) for s in product((-1, 1), repeat=3)]
    autos = [(A, spin(A, p)) for A in autos]
    reps, owners, transports = [], {}, {}
    for l in [ell0] + planes:
        if l in owners:
            continue
        reps.append(l)
        for A, sign in autos:
            t = pull(l, A, p)  # A is its own inverse.
            owners[t] = l
            transports.setdefault(t, []).append(sign)
    assert set(owners) == set(planes)

    edges = {q: neighbours(q, p) for q in qs}
    result = {}
    for d in (1, 2, p, 2*p):
        values = {t: {chi(d, p, s) for s in ss} for t, ss in transports.items()}
        good = [l for l in reps if values[l] == {1}]
        if d == d0:
            require(ell0 in good, "The proposed unit value is incompatible with its stabilizer.")
        entries = {}
        for t, l in owners.items():
            if l in good:
                assert len(values[t]) == 1
                entries[t] = (good.index(l), next(iter(values[t])))

        polys = {}
        for q in qs:
            T = zeros(len(good))
            for i, l in enumerate(good):
                for C, sign in edges[q]:
                    # The q-modification does not change the p-condition.
                    # Transporting it back by g=C/q gives covector l*C mod p.
                    t = pull(l, C, p)
                    assert t in owners
                    if t in entries:
                        j, value = entries[t]
                        T[i, j] += chi(d, p, sign) * value
            f = cp(T)
            if d == 1:
                assert all(sum(T.row(i)) == q + 1 for i in range(T.rows))
                f = f.exquo(Poly(X - (q + 1), X, domain=QQ))
            polys[q] = f
        result[d] = (len(good) - int(d == 1), polys)
    return result


I2 = (1, 0, 0, 1)
S = (0, -1, 1, 0)
R = (0, -1, 1, -1)
U = (1, 1, 0, 1)


def mul(g, h):
    a, b, c, d = g
    e, f, u, v = h
    return (a*e + b*u, a*f + b*v, c*e + d*u, c*f + d*v)


class Symbols:
    """Rational weight-two relative modular symbols for Gamma_0(N)."""

    def __init__(self, N):
        self.N = N
        self.index = {}
        reps = []
        units = [u for u in range(N) if gcd(u, N) == 1]

        def add(g):
            c, d = g[2:]
            if (c % N, d % N) not in self.index:
                i = len(reps)
                reps.append(g)
                for u in units:
                    self.index[u*c % N, u*d % N] = i

        add(I2)
        for g in reps:
            add(mul(g, S))
            add(mul(g, U))
        n = len(reps)

        def permutation(h):
            return [self.index[c % N, d % N] for c, d in
                    (mul(g, h)[2:] for g in reps)]

        s, r, u = map(permutation, (S, R, U))
        relations = []
        for i in range(n):
            for orbit in ((i, s[i]), (i, r[i], r[r[i]])):
                if i == min(orbit):
                    row = [0]*n
                    for j in orbit:
                        row[j] += 1
                    relations.append(row)
        echelon, piv = Matrix(relations).rref()
        free = [j for j in range(n) if j not in piv]
        self.basis = [reps[j] for j in free]
        self.P = zeros(len(free), n)
        for h, j in enumerate(free):
            self.P[h, j] = 1
            for i, k in enumerate(piv):
                self.P[h, k] = -echelon[i, j]

        # Cusps are right translation orbits of infinity; the boundary of
        # [g(0),g(infinity)] is cusp(g) - cusp(gS).
        cusp = [-1]*n
        nc = 0
        for i in range(n):
            if cusp[i] < 0:
                j = i
                while cusp[j] < 0:
                    cusp[j] = nc
                    j = u[j]
                nc += 1
        self.boundary = zeros(nc, len(free))
        for h, j in enumerate(free):
            self.boundary[cusp[j], h] += 1
            self.boundary[cusp[s[j]], h] -= 1

    @lru_cache(None)
    def path(self, a, b):
        # Continued-fraction edges from infinity to a/b. Flip one column
        # when needed to obtain an SL_2 representative without reversing
        # the endpoints.
        if b < 0:
            a, b = -a, -b
        edges = []
        h0, k0, h1, k1 = 0, 1, 1, 0
        while b:
            z, rem = divmod(a, b)
            h, k = z*h1 + h0, z*k1 + k0
            det = h*k1 - h1*k
            assert abs(det) == 1
            edges.append(self.index[k % self.N, det*k1 % self.N])
            h0, k0, h1, k1 = h1, k1, h, k
            a, b = b, rem
        return tuple(edges)

    def action(self, target, matrices):
        A = zeros(target.P.cols, len(self.basis))
        for j, g in enumerate(self.basis):
            for m in matrices:
                a, b, c, d = mul(m, g)
                for i in target.path(a, c):
                    A[i, j] += 1
                for i in target.path(b, d):
                    A[i, j] -= 1
        return target.P * A


def atkin(N, m):
    v = N // m
    t = pow(m, -1, v) if v > 1 else 0
    return (m, (m*t - 1) // v, N, m*t)  # determinant m, exact divisor m


def classical(src, lower, m, p, qs):
    N = src.N
    I = eye(len(src.basis))
    # Compact cycles are the boundary kernel. Complex conjugation on paths
    # negates their rational endpoints; its plus part gives one copy of the
    # weight-two cusp space for Hecke and normalized Atkin-Lehner spectra.
    common = [src.boundary, src.action(src, [(-1, 0, 0, 1)]) - I]

    # Pushforwards are dual to oldform pullbacks. At 4p^2 the excluded
    # primitive levels divide p^2; at 8p^2 they divide 4p^2. The joint
    # kernel annihilates precisely the span of their degeneracy images.
    ratio = N // lower.N
    for t in range(1, ratio + 1):
        if ratio % t == 0:
            common.append(src.action(lower, [(t, 0, 0, 1)]))

    W2 = src.action(src, [atkin(N, m)])
    Wp = src.action(src, [atkin(N, p*p)])
    hecke = {q: src.action(src, [(q, 0, 0, 1)] + [(1, a, 0, q) for a in range(q)])
             for q in qs}

    result = {}
    for s2 in (-1, 1):
        for sp in ((None, -1, 1) if m == 4 else (-1, 1)):
            equations = common + [W2 - s2*I]
            if sp is not None:
                equations.append(Wp - sp*I)
            basis = Matrix.vstack(*equations).nullspace()
            polys = {}
            if basis:
                V = Matrix.hstack(*basis)
                rows = list(V.T.rref()[1])
                cols = list(range(V.cols))
                left = V.extract(rows, cols).inv()
                for q, T in hecke.items():
                    Y = T * V
                    H = left * Y.extract(rows, cols)
                    assert V * H == Y
                    polys[q] = cp(H)
            else:
                polys = {q: ONE for q in qs}
            result[s2, sp] = (len(basis), polys)
    return result


def check(w):
    p, k, d0 = w["p"], w["k"], w["d"]
    require(isprime(p) and p % 2 == 1 and d0 in (1, 2, p, 2*p),
            "The parameters are outside the conjecture.")
    require(k == 0, "The supplied orbit function is a degree-zero witness only.")
    qs = []
    n = 2
    while len(qs) < 4:
        if isprime(n) and (2*p) % n:
            qs.append(n)
        n += 1

    lattice = lattice_spaces(w, qs)
    low, four, eight = (Symbols(m*p*p) for m in (1, 4, 8))
    A = classical(four, low, 4, p, qs)
    B = classical(eight, four, 8, p, qs)

    comparisons = {}
    for d, (ldim, lp) in lattice.items():
        s2 = 1 if d % 2 == 0 else -1
        sp = -1 if d % p == 0 else 1
        bdim, bp = B[s2, sp]
        for reading, first_p in (("printed", None), ("two_sign", sp)):
            adim, ap = A[s2, first_p]
            dim = adim + bdim
            polys = {q: ap[q] * bp[q] for q in qs}
            comparisons[d, reading] = (dim, [q for q in qs if lp[q] != polys[q]])

    ldim = lattice[d0][0]
    a, b = (comparisons[d0, r] for r in ("printed", "two_sign"))
    if ldim != a[0] and ldim != b[0]:
        rhs = (f"{a[0]} under either sign reading" if a[0] == b[0] else
               f"{a[0]} and {b[0]} under the respective sign readings")
        return {"refutes": True, "reason":
                f"The lattice space has dimension {ldim}, whereas the classical side has dimension {rhs}."}
    if (ldim != a[0] or a[1]) and (ldim != b[0] or b[1]):
        return {"refutes": True, "reason":
                "Both sign readings disagree with the lattice space in dimension or in an away-prime Hecke polynomial."}
    return {"refutes": False, "reason":
            "The witness does not establish a dimension or tested Hecke obstruction under both sign readings."}


if __name__ == "__main__":
    witness = json.load(sys.stdin) if sys.argv[1:] == ["--stdin"] else json.loads(WITNESS)
    try:
        answer = check(witness)
    except InvalidWitness as exc:
        answer = {"refutes": False, "reason": str(exc)}
    print(json.dumps(answer))
```
