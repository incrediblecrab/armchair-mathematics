```python
import json
from itertools import product
from math import gcd, isqrt

from sympy import Integer, Matrix, diag, eye, isprime


WITNESS = r'''{"genus": 4, "p": 3, "k": 0, "d": 2, "G": [[1, 0, 0], [0, 2, 0], [0, 0, 9]], "ambient_gram_U": [[1, 0, 0], [0, 1, 0], [0, 0, 2]], "supporting_classes": [{"basis_columns_in_U": [[3, 0, 0], [-1, 1, 0], [-1, 0, 1]], "gram": [[9, -3, -3], [-3, 2, 1], [-3, 1, 3]]}], "N": 36, "weight": 2, "W4_sign": 1, "W9_sign": 1, "lattice_dimension": 1, "classical_dimension": 0}'''


def embeddings(U, H):
    """Enumerate all integral B with B.T * U * B = H for positive diagonal U."""
    diagonal = tuple(map(int, U.diagonal()))
    pools = []
    for i in range(3):
        n = int(H[i, i])
        bounds = [isqrt(n // a) for a in diagonal]
        box = product(*(range(-b, b + 1) for b in bounds))
        pools.append([Matrix(v) for v in box
                      if sum(a*x*x for a, x in zip(diagonal, v)) == n])
    for columns in product(*pools):
        B = Matrix.hstack(*columns)
        if B.T * U * B == H:
            yield B


def split_rank_two(H, p):
    radical_size = 0
    isotropic_outside_radical = False
    for v in product(range(p), repeat=3):
        Hv = tuple(int(x) % p for x in H * Matrix(v))
        if not any(Hv):
            radical_size += 1
        elif sum(x*y for x, y in zip(v, Hv)) % p == 0:
            isotropic_outside_radical = True
    return radical_size == p and isotropic_outside_radical


def normal_key(row, p):
    row = tuple(int(x) % p for x in row)
    scale = pow(next(x for x in row if x), -1, p)
    return tuple(x * scale % p for x in row)


def kernel_basis(row, p):
    i = next(i for i, x in enumerate(row) if x)
    B = eye(3)
    for j in range(3):
        B[i, j] = p if j == i else -row[j]
    return B


def spin_character(A, U, primes):
    h = A.det() * A
    I = eye(3)
    a = Integer(1)
    for i in range(3):
        # Reflect h(e_i) onto e_i without moving the previously fixed axes.
        v = h[:, i] - I[:, i]
        if any(v):
            dual = v.T * U
            norm = (dual * v)[0]
            a *= norm / 2
            h = (I - 2 * v * dual / norm) * h
    if h != I:
        raise ArithmeticError("Incomplete reflection factorization")
    num, den = a.as_numer_denom()
    m = int(num * den)  # Same square class as num/den.
    sign = 1
    for r in primes:
        while m % r == 0:
            m //= r
            sign = -sign
    return sign


def lattice_space(U, p, d, records):
    # The p-primary dual quotient is cyclic of order p^2 (rank two mod p).
    # Its unique order-p subgroup pairs integrally, since it is generated
    # by p times a generator. Thus there is a unique integral index-p
    # overlattice, of determinant 2, and every isometry extends to it.
    #
    # Every positive integral ternary lattice of determinant 2 is U:
    # in ranks 3 and 2 the open ball of radius sqrt(2) has volume greater
    # than 2^rank * sqrt(2), by pi > 3. Minkowski gives a norm-one vector,
    # which splits off integrally, twice; the last line has norm 2.
    normals = {normal_key(v, p) for v in product(range(p), repeat=3) if any(v)}
    good = set()
    for row in normals:
        B = kernel_basis(row, p)
        if split_rank_two(B.T * U * B, p):
            good.add(row)

    # These kernels equal U locally away from p. At odd p the nonsingular
    # split binary block lifts to a hyperbolic plane by Hensel's lemma;
    # the remaining line is determined up to a unit square by the determinant.
    primes = [r for r in (2, p) if d % r == 0]
    group = [(A, spin_character(A, U, primes)) for A in embeddings(U, U)]
    class_id = {}
    supporting = []
    for row in sorted(good):
        if row in class_id:
            continue
        images = [(normal_key(Matrix([row]) * A, p), sign) for A, sign in group]
        orbit = {target for target, _ in images}
        if not orbit <= good or not orbit.isdisjoint(class_id):
            raise ArithmeticError("Inconsistent lattice orbit")
        class_id.update(dict.fromkeys(orbit, row))
        # In degree zero a scalar on the representative extends precisely
        # when every stabilizer element has character +1.
        if all(sign == 1 for target, sign in images if target == row):
            supporting.append(row)

    def supplied_class(record):
        B = Matrix(record["basis_columns_in_U"]).T
        if (B.shape != (3, 3) or not all(x.is_Integer for x in B)
                or abs(B.det()) != p or B.T * U * B != Matrix(record["gram"])):
            return None
        return next((rep for row, rep in class_id.items()
                     if all(x % p == 0 for x in Matrix([row]) * B)), None)

    supplied = [supplied_class(record) for record in records]
    support_matches = None not in supplied and sorted(supplied) == supporting
    return len(supporting) - int(d == 1), support_matches


def classical_dimension(N, weight, sign4, signp2):
    # Left Gamma_0(N) cosets are primitive bottom rows mod N up to units.
    # Right translation by T acts by (c,d) -> (c,c+d); its cycles are cusps.
    units = [u for u in range(N) if gcd(u, N) == 1]

    def key(c, d):
        return min((u*c % N, u*d % N) for u in units)

    remaining = {key(c, d) for c, d in product(range(N), repeat=2)
                 if gcd(gcd(c, d), N) == 1}
    index = len(remaining)
    cusps = 0
    while remaining:
        row = next(iter(remaining))
        cusps += 1
        while row in remaining:
            remaining.remove(row)
            c, d = row
            row = key(c, c + d)

    def atkin_lehner(q):
        m = N // q
        t = pow(q, -1, m)
        return Matrix([[q, (q*t - 1) // m], [N, q*t]])

    fricke = Matrix([[0, -1], [N, 0]])
    gamma = atkin_lehner(4) * atkin_lehner(N // 4) * fricke.inv()
    if not (all(x.is_Integer for x in gamma) and gamma.det() == 1
            and gamma[1, 0] % N == 0):
        raise ArithmeticError("Atkin-Lehner product not verified at level N")

    # The normalized Fricke slash factor at its fixed point i/sqrt(N)
    # is i^(-weight). A different eigenvalue forces an interior zero.
    forced_zero = sign4 * signp2 != (-1)**(weight // 2)
    # The valence formula gives total weighted zero order weight*index/12;
    # a cusp form spends at least one at every cusp (in its width parameter).
    # Excluding the signs in the FULL cusp space also excludes every lift.
    budget = weight * index
    if budget < 12 * cusps or (budget == 12 * cusps and forced_zero):
        return 0
    raise ArithmeticError("The valence bound does not decide these data")


def check(w):
    p, k, d = w["p"], w["k"], w["d"]
    if not (w["genus"] == 4 and k == 0 and isprime(p) and p % 2 == 1
            and d in (1, 2, p, 2*p)):
        return False, "The parameters are not those of an admissible degree-zero genus-4 witness."

    U, G = Matrix(w["ambient_gram_U"]), Matrix(w["G"])
    if U != diag(1, 1, 2):
        return False, "The supplied ambient Gram matrix is not the stated diagonal model."
    if (G.shape != (3, 3) or G != G.T or not all(x.is_Integer for x in G)
            or not all(G[:i, :i].det() > 0 for i in (1, 2, 3))
            or G.det() != 2*p*p or not split_rank_two(G, p)):
        return False, "The supplied Gram matrix fails the genus conditions."
    if next(embeddings(U, G), None) is None:
        return False, "The supplied Gram matrix has no index-p embedding in the determinant-two lattice."

    a, support_matches = lattice_space(U, p, d, w["supporting_classes"])
    N, weight = 4*p*p, 2*k + 2
    s4 = 1 if d % 2 == 0 else -1
    sp = -1 if d % p == 0 else 1
    c = classical_dimension(N, weight, s4, sp)

    fields = ("N", "weight", "W4_sign", "W9_sign", "lattice_dimension", "classical_dimension")
    matches = support_matches and tuple(w[f] for f in fields) == (N, weight, s4, sp, a, c)
    note = "" if matches else " (some supplied annotations disagree)"
    if a != c:
        return True, f"The lattice space has dimension {a} and the signed classical space has dimension {c}, so they cannot be Hecke-isomorphic{note}."
    return False, f"Both spaces have dimension {a}, so the proposed dimension obstruction fails{note}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
