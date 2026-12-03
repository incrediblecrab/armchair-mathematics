```python
from itertools import permutations
import sympy as sp

t = sp.symbols("t")


def det_it(A):
    # Reverse the characteristic polynomial to get det(I - tA).
    return sum(c * t**i for i, c in enumerate(A.charpoly().all_coeffs()))


def seed_series(U):
    # At height k, put r=(k-w)/2. The base is -conv(e_i)+[0,u],
    # so x=c*u-y with 0<=c<=r<=k, y_i>=0, sum(y_i)=r.
    # In particular c=(sum(x_i)+r)/3 is unique and 6c is integral.
    #
    # Write c=a+j/6, 0<=j<6, and n_i=a-x_i. Then n_i>=0.
    # For N=sum(n_i), the remaining conditions are exactly
    # r=N+j/2, 0<=a<=N+floor(j/3), k>=N+ceil(j/2).
    # Conversely these parameters reconstruct x and the integral w=k-2r.
    #
    # Fixed x means n_i is constant on each cycle of U. Thus H counts
    # fixed tuples by N: each cycle of length l contributes 1/(1-t^l).
    H = 1 / sp.factor(det_it(U))
    weighted = t * sp.diff(H, t)
    return sp.factor(sum(
        t**((j + 1) // 2) * (weighted + (1 + j // 3) * H)
        for j in range(6)
    ) / (1 - t))


def prism_series(j, sign):
    # Each quotient lattice class has a unique integral representative a
    # with min(a)=0. It belongs to k*conv(e_bar_i) iff sum(a)<=k:
    # add (k-sum(a))/5 to all coordinates to obtain the real simplex lift.
    # Subtracting tuples with every entry positive gives (1-t^5)/(1-t)^5
    # by sum(a); summing over k>=sum(a) supplies one more 1/(1-t).
    # A nonidentity rotation fixes only the all-zero normalized tuple.
    B = (1 - t**5) / (1 - t)**6 if j == 0 else 1 / (1 - t)
    # The interval contributes 2k+1 choices at height k, or just 0 if flipped.
    return sp.factor(B + 2 * t * sp.diff(B, t) if sign == 1 else B)


def s3_orbits(values):
    # Coset characters, in class order (identity, transposition, 3-cycle),
    # for stabilizers S3, A3, C2, {1}: (1,1,1),(2,0,2),(3,1,0),(6,0,0).
    # These exhaust the subgroups up to conjugacy.
    if any(not v.is_Integer or v < 0 for v in values):
        return None
    n, f2, f3 = map(int, values)
    for one in range(min(f2, f3) + 1):
        two, remainder = divmod(f3 - one, 2)
        three = f2 - one
        rest = n - one - 2 * two - 3 * three
        if remainder == 0 and rest >= 0 and rest % 6 == 0:
            return one, two, three, rest // 6
    return None


def audit():
    I3, I4 = sp.eye(3), sp.eye(4)
    u = sp.ones(3, 1)
    S = [sp.Matrix([0, 0, 0, 1, 1])]
    for i in range(3):
        for x in (-I3[:, i], u - I3[:, i]):
            S.append(sp.Matrix([*x, -1, 1]))

    # The first four unit-vector images form a lattice basis of the quotient.
    bars = [I4[:, i] for i in range(4)] + [-sp.ones(4, 1)]
    T = [sp.Matrix([v, *b, 1]) for v in (-1, 1) for b in bars]
    V = ([s.col_join(sp.zeros(6, 1)) for s in S] +
         [sp.zeros(5, 1).col_join(q) for q in T])
    points = {tuple(v) for v in V}
    dim = sp.Matrix.hstack(*(v - V[0] for v in V[1:])).rank()

    Z = sp.Matrix.hstack(*bars[1:])
    action = {}
    for p in permutations(range(3)):
        U = sp.Matrix.hstack(*(I3[:, i] for i in p))
        for j in range(5):
            action[p, j] = sp.diag(U, 1, 1, U.det(), Z**j, 1)

    height = sp.zeros(1, 11)
    height[0, 4] = height[0, 10] = 1
    law = all(
        A * B == action[tuple(p[i] for i in q), (a + b) % 5]
        for (p, a), A in action.items() for (q, b), B in action.items()
    )
    checks = {
        "S3 x C5 multiplication law": law,
        "integral unimodular action": all(
            all(x.is_Integer for x in A) and abs(A.det()) == 1
            for A in action.values()
        ),
        "split height projection (section 1 -> e_h)":
            (height * sp.eye(11)[:, 4])[0] == 1,
        "trivial action on height": all(height * A == height for A in action.values()),
        "integral defining points at height one": all(
            all(x.is_Integer for x in v) and (height * v)[0] == 1 for v in V
        ),
        "full dimension in height slice": dim == len(V[0]) - 1,
        "invariant convex hull": all(
            {tuple(A * v) for v in V} == points for A in action.values()
        ),
    }
    print(f"|G|={len(action)}, lattice rank={len(V[0])}, "
          f"defining points={len(points)}, affine dimension={dim}")
    for label, ok in checks.items():
        print(f"{label}: {ok}")
    if not all(checks.values()):
        return "DOES-NOT-REFUTE"

    reps = ((0, 1, 2), (1, 0, 2), (1, 2, 0))
    sizes = (1, 3, 2)
    chars = ((1, 1, 1), (1, -1, 1), (2, 0, -1))
    phi = []
    for name, p in zip(("identity", "transposition", "3-cycle"), reps):
        ES = seed_series(action[p, 0][:3, :3])
        row = []
        for j in range(5):
            A = action[p, j]
            ET = prism_series(j, A[5, 5])
            D = sp.factor(det_it(A))
            # The join cone is the direct sum of the two cones. Its fixed
            # lattice points split uniquely, and their two heights add.
            row.append(sp.cancel(D * ES * ET))
            if j <= 1:
                print(f"({name},z^{j}): EES_S={ES}, EES_T={ET}, "
                      f"det(I-t*rho)={D}, phi={row[-1]}")
        assert all(f == row[1] for f in row[2:]), "Nonidentity rotation traces differ"
        phi.append((row[0], row[1]))
    print("All four nonidentity rotation powers have identical traces.")

    if not all(f.is_polynomial(t) for row in phi for f in row):
        # The identity numerator is the lattice polytope's h*-polynomial.
        # Beyond its degree a genuine coefficient of dimension zero must vanish.
        print("Nonpolynomial numerator at a class, hence not effective.")
        return "DOES-NOT-REFUTE"

    phi = [(sp.Poly(a, t), sp.Poly(b, t)) for a, b in phi]
    degree = max(f.degree() for row in phi for f in row)
    effective = True
    print("Multiplicity triples are ordered (trivial, sign, standard) for S3.")
    for i in range(degree + 1):
        multiplicities = []
        # Irreducibles are tensor products. In the character inner product,
        # the sum of a C5 character over nonidentity powers is 4 or -1.
        for weight in (4, -1):
            values = [a.nth(i) + weight * b.nth(i) for a, b in phi]
            multiplicities.append(tuple(
                sp.Rational(sum(n * c * v for n, c, v in zip(sizes, chi, values)), 30)
                for chi in chars
            ))
        effective = effective and all(
            m.is_Integer and m >= 0 for ms in multiplicities for m in ms
        )
        print(f"degree {i}: trivial C5 weight {multiplicities[0]}, "
              f"each nontrivial C5 weight {multiplicities[1]}")
    print("Effective in every degree:", effective)

    v0 = tuple(a.eval(1) for a, b in phi)
    v1 = tuple(b.eval(1) for a, b in phi)
    print("phi[1] on (identity, transposition, 3-cycle):",
          "at 1 in C5 =", v0, "; at each nonidentity power =", v1)

    # Every subgroup splits: (s,c)^6=(1,c), so both components of any
    # subgroup element belong to the subgroup. Thus every transitive G-set
    # is an S3 coset set times either a singleton or a regular C5-set.
    # The singleton part must have character v1, and the regular part
    # must have S3 character (v0-v1)/5. These conditions also suffice.
    free = tuple(sp.Rational(a - b, 5) for a, b in zip(v0, v1))
    fixed_orbits, free_orbits = s3_orbits(v1), s3_orbits(free)
    print("Required S3 characters for singleton and regular C5 factors:", v1, free)
    print("S3 orbit counts by size (1,2,3,6); None means infeasible:",
          fixed_orbits, free_orbits)
    print("Required sign multiplicity on the C5-fixed set:",
          sp.Rational(v1[0] - 3 * v1[1] + 2 * v1[2], 6))
    perm = fixed_orbits is not None and free_orbits is not None
    print("Equivariant volume is a permutation representation:", perm)
    return "REFUTES" if effective and not perm else "DOES-NOT-REFUTE"


if __name__ == "__main__":
    print("VERDICT:", audit())
```
