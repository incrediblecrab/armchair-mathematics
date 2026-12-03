```python
from itertools import permutations, product
from math import comb, lcm, prod

import sympy as sp


t = sp.Symbol("t")


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def compose(p, q):
    return tuple(p[i] for i in q)


def move(p, v):
    result = [0] * len(v)
    for i, j in enumerate(p):
        result[j] = v[i]
    return tuple(result)


def y_action(g):
    return tuple(j - 5 for j in g[5:])


def cycle_lengths(p):
    unseen = set(range(len(p)))
    lengths = []
    while unseen:
        i = next(iter(unseen))
        n = 0
        while i in unseen:
            unseen.remove(i)
            i = p[i]
            n += 1
        lengths.append(n)
    return tuple(sorted(lengths))


def q_factor(p):
    cycles = cycle_lengths(p)
    period = lcm(*cycles)
    power = len(cycles) + 2

    # The fixed polytope is the image of Q under averaging over <p>, so
    # its vertex denominators divide period in the fixed-coordinate lattice.
    # Its dimension is at most len(cycles)+1 (one x per cycle, and w).
    # By rational Ehrhart theory each residue subsequence is polynomial
    # of degree < power. Thus (1-t^period)^power times its series has
    # degree < period*power: the following finite count determines it exactly.
    counts = []
    for k in range(period * power):
        count = 0
        for x in product(range(-k, k + 1), repeat=len(cycles)):
            twice_sum = 2 * sum(n * a for n, a in zip(cycles, x))
            lower = max(0, 6 * max(x))
            # At w=k-d the base has weight b=d/2. Its x coordinates are
            # s*u-v with 0<=s<=b, v>=0, sum(v)=b. Hence 6s=2*sum(x)+d,
            # and membership is exactly lower <= 6s <= 3d.
            count += sum(lower <= twice_sum + d <= 3 * d
                         for d in range(2 * k + 1))
        counts.append(count)

    numerator = sum(
        t**k * sum((-1)**j * comb(power, j) * counts[k - period * j]
                   for j in range(k // period + 1))
        for k in range(len(counts))
    )
    ees = sp.cancel(numerator / (1 - t**period)**power)
    det = (1 - t)**2 * prod(1 - t**n for n in cycles)  # w,h fixed
    print("Q cycles:", cycles, "fixed counts from k=0:", counts,
          "fixed Ehrhart series:", sp.factor(ees))
    return sp.cancel(det * ees)


def s3_multiplicities(values):
    # Class order: identity, transposition, three-cycle.
    table = ((1, 1, 1), (1, -1, 1), (2, 0, -1))
    return tuple(
        sp.Rational(1, 6) * sum(n * a * b for n, a, b
                                in zip((1, 3, 2), row, values))
        for row in table
    )


def s3_orbits(values):
    # The four stabilizers up to conjugacy are S3, A3, C2, 1.
    # Their orbit characters are (1,1,1), (2,0,2), (3,1,0), (6,0,0).
    if any(not x.is_integer or x < 0 for x in values):
        return None
    dim, trans, three = map(int, values)
    for n1 in range(min(trans, three) + 1):
        n2, r2 = divmod(three - n1, 2)
        n3 = trans - n1
        n6, r6 = divmod(dim - n1 - 2 * n2 - 3 * n3, 6)
        if r2 == r6 == 0 and n6 >= 0:
            return n1, n2, n3, n6
    return None


def main():
    q = [(0, 0, 0, 1, 1)] + [
        tuple(d - a for a in unit(3, i)) + (-1, 1)
        for i in range(3) for d in (0, 1)
    ]
    vertices = [v + (0,) * 10 for v in q]
    vertices += [(0,) * 5 + unit(10, i) for i in range(10)]
    height = (0, 0, 0, 0, 1) + (1,) * 10

    # L is the union of the cosets c/3 + Z^10 for these canonical residues.
    code = {a + tuple((-v) % 3 for v in a)
            for a in product(range(3), repeat=5) if sum(a) % 3 == 0}

    actions = {}
    for p in permutations(range(3)):
        odd = sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) % 2
        for k in range(5):
            actions[p, k] = p + (3, 4) + tuple(
                5 + 5 * ((b + odd) % 2) + (i + k) % 5
                for b in range(2) for i in range(5)
            )

    dim = sp.Matrix([[a - b for a, b in zip(v, vertices[0])]
                     for v in vertices[1:]]).rank()
    heights = {sum(a * b for a, b in zip(height, v)) for v in vertices}
    checks = {
        "residues form a subgroup": (0,) * 10 in code and all(
            tuple((x + y) % 3 for x, y in zip(a, b)) in code
            for a in code for b in code),
        "finite group acts linearly": len(actions) == 30 and all(
            sorted(g) == list(range(15)) for g in actions.values()) and all(
            compose(g, h) == actions[compose(p, qperm), (j + k) % 5]
            for (p, j), g in actions.items() for (qperm, k), h in actions.items()),
        "action preserves lattice": all(
            {move(y_action(g), c) for c in code} == code for g in actions.values()),
        "height integral on lattice": all(sum(c) % 3 == 0 for c in code),
        "height attains one on integer lattice": height[4] == 1,
        "action preserves height": all(move(g, height) == height for g in actions.values()),
        "polytope generators in integer sublattice": all(
            isinstance(a, int) for v in vertices for a in v),
        "polytope at height one": heights == {1},
        "polytope invariant": all(
            {move(g, v) for v in vertices} == set(vertices) for g in actions.values()),
        "full dimension in height slice": dim == 14,
    }
    # Z^15 <= M' <= (1/3)Z^15 gives rank 15. The height-one unit e_h
    # splits off Z, with the height kernel as the other summand.
    print("|G| =", len(actions), "image order =", len(set(actions.values())),
          "lattice rank = 15, [M':Z^15] =", len(code),
          "vertex heights =", sorted(heights), "affine dimension =", dim)
    for name, ok in checks.items():
        print(name + ":", ok)
    if not all(checks.values()):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    # The height cone of the join is cone(Q) x R^10_{>=0}, with split
    # lattice and additive height. Its fixed-point series therefore factors.
    # Each nonnegative y has unique integer floor and residue c/3. For g
    # to fix y it must fix both. The fixed floors contribute one geometric
    # factor 1/(1-t^length) per coordinate cycle, canceling det(I-t*g_y).
    rows = []
    for p in ((0, 1, 2), (1, 0, 2), (1, 2, 0)):
        qphi = q_factor(p)
        row = []
        # For j != 0, <(p,z^j)> = <p> x <z> by coprimality. Thus all
        # nonzero powers fix the same residues and give the same result.
        for j in (0, 1):
            yp = y_action(actions[p, j])
            box = sum(t**(sum(c) // 3) for c in code if move(yp, c) == c)
            f = sp.cancel(qphi * box)
            print("S3 cycles:", cycle_lengths(p), "C5:", "identity" if not j else "nonidentity",
                  "fixed residue polynomial:", box, "phi[t]:", f)
            row.append(f)
        rows.append(row)

    if any(not f.is_polynomial(t) for row in rows for f in row):
        # The identity series is the ordinary lattice h*-polynomial. Beyond
        # its degree an effective coefficient of dimension zero must be zero.
        print("Nonpolynomial character evaluation precludes effectiveness.")
        print("VERDICT: DOES-NOT-REFUTE")
        return

    polys = [[sp.Poly(f, t, domain=sp.QQ) for f in row] for row in rows]
    degree = max(f.degree() for row in polys for f in row)
    effective = True
    print("Coefficient multiplicities in S3 order (trivial, sign, standard):")
    for i in range(int(degree) + 1):
        pairs = [(f.nth(i), g.nth(i)) for f, g in polys]
        # Fourier projection on C5: the four nonidentity powers contribute
        # weight sum 4 for the trivial character and -1 for each other one.
        m0, m1 = (s3_multiplicities([(a + weight * b) * sp.Rational(1, 5)
                                     for a, b in pairs]) for weight in (4, -1))
        print("degree", i, "C5 trivial:", m0, "each C5 nontrivial:", m1)
        effective &= all(m.is_integer and m >= 0 for m in m0 + m1)
    print("All coefficients effective:", effective)

    v0 = tuple(f.eval(1) for f, _ in polys)
    v1 = tuple(g.eval(1) for _, g in polys)
    print("phi[1] in S3 class order (identity, transposition, three-cycle):",
          "C5 identity:", v0, "C5 nonidentity:", v1)

    # Every subgroup of S3 x C5 is a product: powers of each element
    # isolate its two components. Each transitive set is consequently an
    # S3 orbit times either a singleton or a regular C5 orbit. The required
    # S3 permutation characters for these two parts are uniquely determined.
    regular = tuple((a - b) * sp.Rational(1, 5) for a, b in zip(v0, v1))
    fixed_orbits, regular_orbits = s3_orbits(v1), s3_orbits(regular)
    print("Required C5-fixed part:", v1, "S3 multiplicities:", s3_multiplicities(v1))
    print("Required regular-C5 orbit part:", regular)
    print("S3 orbit counts by size (1,2,3,6), None = impossible:",
          "fixed part:", fixed_orbits, "regular part:", regular_orbits)
    permutation = fixed_orbits is not None and regular_orbits is not None
    print("Equivariant volume is a permutation representation:", permutation)
    print("VERDICT: REFUTES" if effective and not permutation else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
