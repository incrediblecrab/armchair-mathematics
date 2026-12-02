```python
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd, lcm, prod

from sympy import Matrix, Poly, ZZ, symbols

t = symbols("t")
T = Poly(t, t, domain=ZZ)


def polynomial(coefficients):
    return Poly.from_list(coefficients[::-1], t, domain=ZZ)


def unit(n, i, scale=1):
    return tuple(scale * int(j == i) for j in range(n))


def compose(p, q):
    return tuple(p[i] for i in q)


def move(p, v):
    out = [0] * len(v)
    for i, j in enumerate(p):
        out[j] = v[i]
    return tuple(out)


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p))
                       for j in range(i + 1, len(p)))


def cycle_lengths(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i not in seen:
            n = 0
            while i not in seen:
                seen.add(i)
                n += 1
                i = p[i]
            lengths.append(n)
    return sorted(lengths)


def r_action(p, j):
    swap = int(sign(p) == -1)
    return tuple(5 * ((i // 5 + swap) % 2) + (i % 5 + j) % 5
                 for i in range(10))


def in_lattice(v):
    # All ambient coordinates constructed by the program are integers.
    return sum(v[5:10]) % 2 == 0 and sum(v[10:15]) % 2 == 0


def height(v):
    return v[4] + sum(v[5:15]) // 2


def fixed_q_count(k, lengths):
    # At w=k-j the base has weight alpha=j/2. Its two translated
    # triangles give x=theta*u-y, with 0<=theta<=alpha, y>=0,
    # sum(y)=alpha. Thus 6*theta=2*sum(x)+j and |x_i|<=alpha.
    count = 0
    for j in range(2 * k + 1):
        bound = j // 2
        for x in product(range(-bound, bound + 1), repeat=len(lengths)):
            six_theta = 2 * sum(a * b for a, b in zip(lengths, x)) + j
            if 0 <= six_theta <= 3 * j and 6 * max(x) <= six_theta:
                count += 1
    return count


def q_series(p):
    lengths = cycle_lengths(p)
    D = lcm(*lengths)
    N = len(lengths) + 2

    # Averaging over <p> projects Q onto its fixed polytope. The projected
    # vertices have denominator dividing D in the cycle-coordinate lattice.
    # There are len(lengths) free x coordinates and one w coordinate.
    # By rational Ehrhart theory the counts on each residue modulo D are
    # polynomial of degree < N. Hence multiplication by (1-t^D)^N kills
    # every coefficient from degree D*N onward (Nth finite differences).
    counts = [fixed_q_count(k, lengths) for k in range(D * N)]
    numerator = polynomial([
        sum((-1) ** i * comb(N, i) * counts[k - i * D]
            for i in range(k // D + 1))
        for k in range(D * N)
    ])
    det_q = (1 - T) ** 2 * prod(1 - T ** n for n in lengths)
    print(f"S3 cycle lengths {lengths}: fixed-Q counts from k=0: {counts}; "
          f"period divides {D}")
    return numerator, (1 - T ** D) ** N, det_q


def s3_orbit_counts(values):
    # In class order (identity, transposition, 3-cycle), the transitive
    # S3-sets have characters (1,1,1), (2,0,2), (3,1,0), (6,0,0):
    # their stabilizers are S3, A3, C2, 1, exhausting subgroup conjugacy types.
    dim, trans, three = values
    for a in range(min(dim, trans, three) + 1):
        b, rem2 = divmod(three - a, 2)
        c = trans - a
        d, rem6 = divmod(dim - a - 2 * b - 3 * c, 6)
        if rem2 == rem6 == 0 and d >= 0:
            return a, b, c, d
    return None


def permutation_test(volume):
    # Every subgroup of S3 x C5 splits: the 25th and 6th powers of
    # (s,z^j) are (s,1) and (1,z^j). Thus every transitive G-set is an
    # S3 coset set times either a singleton or the regular C5-set.
    if any(any(x != row[1] for x in row[2:]) for row in volume):
        print("Nonidentity C5 powers disagree, impossible for a G-set.")
        return False

    fixed = tuple(row[1] for row in volume)
    diff = tuple(row[0] - row[1] for row in volume)
    print("Required character of the z-fixed S3-set:", fixed)
    print("Sign multiplicity on that set:",
          Fraction(fixed[0] - 3 * fixed[1] + 2 * fixed[2], 6))
    if any(x % 5 for x in diff):
        print("The complementary character is not divisible by 5.")
        return False

    free_orbits = tuple(x // 5 for x in diff)
    print("Required S3-character on the free C5-orbits:", free_orbits)
    a, b = s3_orbit_counts(fixed), s3_orbit_counts(free_orbits)
    print("S3 orbit counts in sizes (1,2,3,6), None = infeasible:",
          "z-fixed:", a, "free-orbit quotient:", b)
    return a is not None and b is not None


def audit():
    Q = [(0, 0, 0, 1, 1)] + [
        tuple(b - int(i == j) for j in range(3)) + (-1, 1)
        for i in range(3) for b in (0, 1)
    ]
    R = [unit(10, i, 2) for i in range(10)]
    V = [q + (0,) * 10 for q in Q] + [(0,) * 5 + r for r in R]
    vertex_set = set(V)

    # In each parity block, subtracting multiples of f_i-f_last leaves
    # the even block sum in the last coordinate.
    basis = [unit(15, i) for i in range(5)]
    for last in (9, 14):
        basis.extend(tuple(int(j == i) - int(j == last) for j in range(15))
                     for i in range(last - 4, last))
        basis.append(unit(15, last, 2))
    B = Matrix(basis)
    rank = B.rank()
    height_gcd = gcd(*(height(v) for v in basis))
    dim = Matrix([[a - b for a, b in zip(v, V[0])] for v in V[1:]]).rank()

    S = list(permutations(range(3)))
    action = {(p, j): p + (3, 4) + tuple(5 + i for i in r_action(p, j))
              for p in S for j in range(5)}
    group_ok = (
        all(sorted(a) == list(range(15)) for a in action.values())
        and all(compose(a, b) == action[compose(p, q), (j + k) % 5]
                for (p, j), a in action.items() for (q, k), b in action.items())
    )
    lattice_ok = all(in_lattice(move(a, v)) for a in action.values() for v in basis)
    height_ok = all(height(move(a, v)) == height(v)
                    for a in action.values() for v in basis)
    integral_slice = all(in_lattice(v) and height(v) == 1 for v in V)
    invariant = all({move(a, v) for v in V} == vertex_set for a in action.values())

    print(f"|S3 x C5|={len(action)}, linear group action={group_ok}, "
          f"lattice preserved={lattice_ok}, height equivariant={height_ok}")
    print(f"Lattice rank={rank}, ambient index={abs(B.det())}, "
          f"gcd of basis heights={height_gcd} (1 gives an integral splitting)")
    print(f"All generators of P are height-one lattice points={integral_slice}, "
          f"P invariant={invariant}, affine dimension={dim}")
    if not all((group_ok, lattice_ok, height_ok, integral_slice, invariant,
                height_gcd == 1, dim == rank - 1)):
        return "DOES-NOT-REFUTE"

    reps = [(0, 1, 2), (1, 0, 2), (1, 2, 0)]
    sizes = [sum(cycle_lengths(p) == cycle_lengths(s) for p in S) for s in reps]
    residues = [v for v in product(range(2), repeat=10) if in_lattice((0,) * 5 + v)]
    phi = []
    for p in reps:
        q_num, q_den, det_q = q_series(p)
        row = []
        for j in range(5):
            r = r_action(p, j)
            coeff = [0] * 6
            for v in residues:
                if move(r, v) == v:
                    coeff[sum(v) // 2] += 1
            r_num = polynomial(coeff)

            # The join cone is the direct product of the two cones, with
            # heights adding, so fixed-point Ehrhart series multiply.
            # The R cone is the orthant. Write each point uniquely as v+2y
            # with v a parity-allowed binary residue and y>=0 integral.
            # Fixed y contributes 1/(1-t^length) per coordinate cycle.
            # These factors cancel det(I-t*rho_R) exactly: the parity
            # lattice has finite index in the coordinate lattice.
            num = q_num * det_q * r_num
            f, rem = num.div(q_den, auto=False)
            if not rem.is_zero:
                print(f"At {(p, j)} phi=({num.as_expr()})/({q_den.as_expr()}) "
                      "is not polynomial. The identity h* is polynomial for a "
                      "lattice polytope, so the nonzero tail cannot be effective.")
                return "DOES-NOT-REFUTE"
            row.append(f)
            print(f"p={p}, z^{j}: R residue numerator={r_num.as_expr()}, "
                  f"phi(t)={f.as_expr()}, phi(1)={f.eval(1)}")
        phi.append(row)

    # The irreducibles are the three S3 irreducibles tensored with all
    # five linear C5 characters. The standard S3 trace counts fixed
    # letters minus one. Compute character inner products in Z[zeta_5].
    s3_chars = [[1] * 3, [sign(p) for p in reps],
                [sum(i == x for i, x in enumerate(p)) - 1 for p in reps]]
    degree = int(max(f.degree() for row in phi for f in row))
    print("Multiplicity rows: trivial, sign, standard; columns: C5 exponents 0..4")
    effective = True
    for k in range(degree + 1):
        mults = []
        for char in s3_chars:
            line = []
            for ell in range(5):
                bins = [0] * 5
                for size, tr, row in zip(sizes, char, phi):
                    for j, f in enumerate(row):
                        bins[(-ell * j) % 5] += size * tr * int(f.nth(k))
                # Reduce using 1+zeta+...+zeta^4=0 before dividing by |G|.
                m, remainder = divmod(bins[0] - bins[4], len(action))
                if bins[1:4] != [bins[4]] * 3 or remainder:
                    print(f"Inconsistent character inner product at degree {k}: {bins}")
                    return "UNDECIDED"
                line.append(m)
            mults.append(line)
        print(f"degree {k}: {mults}")
        effective = effective and all(m >= 0 for line in mults for m in line)
    print(f"All higher coefficients vanish; effective={effective}")

    volume = [[int(f.eval(1)) for f in row] for row in phi]
    print("phi[1], rows identity/transposition/3-cycle, columns z^0..z^4:", volume)
    perm = permutation_test(volume)
    print("Permutation representation:", perm)
    return "REFUTES" if effective and not perm else "DOES-NOT-REFUTE"


if __name__ == "__main__":
    print("VERDICT:", audit())
```
