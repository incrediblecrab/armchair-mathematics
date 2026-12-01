```python
from time import monotonic

DEADLINE = monotonic() + 870

import json
from fractions import Fraction
from math import gcd, isqrt


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


def timed(iterable):
    for item in iterable:
        tick()
        yield item


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ambient_dot(x, y):
    return x[0]*y[0] + x[1]*y[1] + 2*x[2]*y[2]


def lattice_side(p, k, d, keep=False):
    # Every lattice in question has a unique integral index-p enlargement:
    # adjoin v/p for a lift of the radical line mod p. In a basis ending in
    # v, expansion of the determinant about the unit binary minor gives
    # p^2 | (v,v). Conversely any integral index-p enlargement must use
    # that radical line. Its determinant is 2.
    #
    # The only positive integral ternary lattice of determinant 2 is
    # U = <1,1,2>. Minkowski's theorem on the open ball of radius sqrt(2)
    # gives a norm-one vector; after splitting it off, the open disk of
    # the same radius gives another. Thus it suffices to classify plane
    # kernels in U/pU under Aut(U); no neighbour-connectivity assumption.
    #
    # Away from p these kernels give U locally (including at 2). At p
    # a split nonsingular plane gives a hyperbolic unimodular summand,
    # and the remaining p^2-modular line is fixed by the determinant.
    classes = dimension = 0
    supports = []
    for i in timed(range(3)):
        for code in timed(range(p**(2-i))):
            c = [0, 0, 0]
            c[i] = 1
            for j in range(i+1, 3):
                code, c[j] = divmod(code, p)
            cov = tuple(c)
            B = []
            for j in range(3):
                v = [0, 0, 0]
                v[j] = 1
                if j == i:
                    v[i] = p
                else:
                    v[i] = -c[j]
                B.append(tuple(v))
            u, v = [B[j] for j in range(3) if j != i]
            disc = ambient_dot(u, v)**2 - ambient_dot(u, u)*ambient_dot(v, v)
            if pow(disc % p, (p-1)//2, p) != 1:
                continue

            # -I acts trivially on planes, and det(g)g ranges over the
            # proper stabilizer. The norm-one vectors of U are ±e1, ±e2.
            least = True
            order = total = 0
            for swap in (False, True):
                for sx in (-1, 1):
                    for sy in (-1, 1):
                        sz = (-1 if swap else 1)*sx*sy
                        x, y = sx*c[0], sy*c[1]
                        t = (y, x, sz*c[2]) if swap else (x, y, sz*c[2])
                        inv = pow(next(a % p for a in t if a % p), -1, p)
                        image = tuple(a*inv % p for a in t)
                        if image < cov:
                            least = False
                        if image != cov:
                            continue
                        order += 1
                        # Reflecting normals for sign flips are e1,e2,e3;
                        # for the swap use e1-e2. Their Q's are 1/2,1/2,1,1.
                        chi = sx*sy if d % 2 == 0 else 1
                        tr = sz + (0 if swap else sx+sy)
                        # SO(3) character on harmonic polynomials.
                        a, b = 1, tr
                        for _ in timed(range(k)):
                            a, b = b, (tr-1)*b-a
                        total += chi*a
            if least:
                require(order and total % order == 0, "nonintegral invariant dimension")
                classes += 1
                dimension += total//order
                if keep and total:
                    supports.append({
                        "basis_columns_in_U": B,
                        "gram": [[ambient_dot(x, y) for y in B] for x in B]
                    })
    # Strict reading: no other (k,d) loses a line, even at weight zero.
    return classes, dimension - int((k, d) == (0, 1)), supports


def bezout(a, b):
    x, y, u, v = 1, 0, 0, 1
    while b:
        tick()
        q, r = divmod(a, b)
        a, b, x, u, y, v = b, r, u, x-q*u, v, y-q*v
    require(a == 1, "Bezout inputs not coprime")
    return x, y


def mul(g, h):
    a, b, c, d = g
    x, y, z, w = h
    return (a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w)


def add(row, j, x):
    s = row.get(j, 0) + x
    if s:
        row[j] = s
    else:
        row.pop(j, None)


def insert(pivots, row):
    row = row.copy()
    while row:
        tick()
        j = min(row)
        a = row[j]
        if j not in pivots:
            pivots[j] = {i: Fraction(b, a) for i, b in timed(row.items())}
            return
        for i, b in timed(pivots[j].items()):
            add(row, i, -a*b)


def signed_weight_two(n, signs):
    # Weight-two Manin symbols over Q. All tables are local to this call;
    # the largest level needed is 36, with 72 cosets.
    require(n in (9, 36), "unexpected modular-symbol level")
    lookup, reps = {}, []
    for c in timed(range(n)):
        for d in timed(range(n)):
            if (c, d) in lookup or gcd(gcd(c, d), n) != 1:
                continue
            j = len(reps)
            for u in timed(range(n)):
                if gcd(u, n) == 1:
                    lookup[u*c % n, u*d % n] = j
            e = d
            while gcd(c, e) != 1:
                tick()
                e += n
            x, y = bezout(c, e)
            reps.append((y, -x, c, e))

    def idx(g):
        return lookup[g[2] % n, g[3] % n]

    def path(a, b):
        # Edges of the continued-fraction path from infinity to a/b.
        if b < 0:
            a, b = -a, -b
        l, m, h, k = 0, 1, 1, 0
        while b:
            tick()
            q, r = divmod(a, b)
            H, K = q*h+l, q*k+m
            det = H*k-h*K
            require(abs(det) == 1, "non-unimodular path edge")
            yield lookup[K % n, det*k % n]
            l, m, h, k = h, k, H, K
            a, b = b, r

    S, T, R = (0, -1, 1, 0), (1, 1, 0, 1), (0, -1, 1, 1)
    rev = [idx(mul(g, S)) for g in timed(reps)]
    ops = []
    for m, sign in signs:
        x, y = bezout(m, n//m)
        ops.append(((m*x, -y, n, m), sign))

    rel, pot = {}, {}
    for j, g in timed(enumerate(reps)):
        r = {j: 1}
        add(r, rev[j], 1)
        insert(rel, r)
        r = {j: 1}
        h = mul(g, R)
        add(r, idx(h), 1)
        add(r, idx(mul(h, R)), 1)
        insert(rel, r)

        # A cusp potential y has y_g = y_{gT}. Its coboundary on the
        # oriented edge g{0,infinity} is y_g - y_{gS}.
        r = {j: 1}
        add(r, idx(mul(g, T)), -1)
        insert(pot, r)
        for W, sign in timed(ops):
            a, b, c, d = mul(W, g)
            r = {j: -sign}
            for i in path(a, c):
                add(r, i, 1)
            for i in path(b, d):
                add(r, i, -1)
            insert(rel, r)
            dr = {}
            for i, v in timed(r.items()):
                add(dr, i, v)
                add(dr, rev[i], -v)
            insert(pot, dr)

    # Signed relative periods modulo signed cusp coboundaries. Constants
    # are the one-dimensional kernel of the potential-to-coboundary map.
    # Compact cohomology contains the holomorphic space and its conjugate,
    # with identical dimensions for these real involution eigenvalues.
    twice = len(pot) - len(rel) + 1
    require(twice >= 0 and twice % 2 == 0, "invalid signed compact cohomology")
    return twice//2


# Independent verification: integral isometries by norm shells, rational
# reflection factorization, and a classical calculation without Manin symbols.

def det3(A):
    a, b, c = A
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def pair(G, x, y):
    return sum(x[i]*G[i][j]*y[j] for i in range(3) for j in range(3))


def gram_of(B):
    U = ((1, 0, 0), (0, 1, 0), (0, 0, 2))
    return [[pair(U, x, y) for y in B] for x in B]


def admissible(B):
    if abs(det3(B)) != 3:
        return False
    G = gram_of(B)
    if det3(G) != 18:
        return False
    # Index three in U proves the 2-adic condition directly.
    radical = 0
    isotropic_off_radical = False
    for t in timed(range(27)):
        x = (t % 3, (t//3) % 3, t//9)
        if all(sum(a*b for a, b in zip(row, x)) % 3 == 0 for row in G):
            radical += 1
        elif pair(G, x, x) % 3 == 0:
            isotropic_off_radical = True
    return radical == 3 and isotropic_off_radical


def shell(G, n):
    D = det3(G)
    bounds = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        # Cauchy-Schwarz in the dual basis.
        bounds.append(isqrt(n*(G[j][j]*G[k][k]-G[j][k]**2)//D))
    a, b, c = bounds
    for i in timed(range(-a, a+1)):
        for j in timed(range(-b, b+1)):
            for k in timed(range(-c, c+1)):
                x = (i, j, k)
                if pair(G, x, x) == n:
                    yield x


def isometries(A, G):
    for x in shell(G, A[0][0]):
        for y in shell(G, A[1][1]):
            if pair(G, x, y) != A[0][1]:
                continue
            for z in shell(G, A[2][2]):
                if (pair(G, x, z) == A[0][2] and pair(G, y, z) == A[1][2]
                        and abs(det3((x, y, z))) == 1):
                    yield (x, y, z)


def spin_sign(G, cols, d):
    s = det3(cols)
    cols = [[s*v for v in x] for x in cols]  # h = det(g)g
    norm = Fraction(1)
    for i in range(3):
        e = [int(i == j) for j in range(3)]
        v = [a-b for a, b in zip(cols[i], e)]
        if any(v):
            # This reflection takes the current image of e_i to e_i
            # without moving any previously fixed basis vector.
            vv = pair(G, v, v)
            norm *= Fraction(vv, 2)
            for j in range(3):
                f = Fraction(2*pair(G, cols[j], v), vv)
                cols[j] = [a-f*b for a, b in zip(cols[j], v)]
    require(all(cols[i][j] == int(i == j) for i in range(3) for j in range(3)),
            "reflection factorization failed")
    sign = 1
    for r in (2, 3):
        if d % r == 0:
            for a in (norm.numerator, norm.denominator):
                while a % r == 0:
                    tick()
                    a //= r
                    sign = -sign
    return sign


def eta4_exponent(a, b, c, d):
    # eta^4 |_2 T = zeta_6 eta^4; eta^4 |_2 S = -eta^4.
    require(a*d-b*c == 1, "eta transformation not in SL2(Z)")
    z = 0
    while c:
        tick()
        q = a//c
        a, b, c, d = -c, -d, a-q*c, b-q*d  # S T^(-q)
        z += q-3
    require(a == d and abs(a) == 1, "bad terminal eta transformation")
    return (z + a*b) % 6


def verify_classical(d):
    # Valence: a nonzero cusp form spends at least one unit of its
    # weight*index/12 divisor degree at each cusp, in local parameters.
    for n in timed(range(1, 37)):
        if 36 % n:
            continue
        index = n
        for r in (2, 3):
            if n % r == 0:
                index = index//r*(r+1)
        cusps = 0
        for c in timed(range(1, n+1)):
            if n % c == 0:
                g = gcd(c, n//c)
                cusps += sum(gcd(i, g) == 1 for i in timed(range(1, g+1)))
        if n < 36:
            require(2*index < 12*cusps, "proper level not excluded by valence")
        else:
            require(2*index == 12*cusps, "unexpected level-36 valence")
    # Thus a_1 is injective at level 36, and every proper divisor has
    # zero cusp space. The eta-quotient criterion gives f=eta(6z)^4:
    # both congruence sums equal 24, 6^4 is square, and all cusp orders
    # are positive. It starts with q, so is the unique primitive form.
    # Compute its normalized involutions by conjugating by diag(6,1)
    # and dividing the matrix by sqrt(m), not by assigning signs at a
    # lower level.
    eigen = []
    for m, a, b, c, e in ((4, 4, -1, 36, -8), (9, 9, 2, 36, 9)):
        require(a*e-b*c == m and c % 36 == a % m == e % m == 0,
                "invalid Atkin-Lehner representative")
        h = (a, 6*b, c//6, e)
        root = isqrt(m)
        require(all(v % root == 0 for v in h), "nonintegral eta conjugate")
        z = eta4_exponent(*(v//root for v in h))
        require(z in (0, 3), "eta multiplier is not a sign")
        eigen.append(1 if z == 0 else -1)
    return int(eigen == [1 if d % 2 == 0 else -1, -1 if d % 3 == 0 else 1])


def verify(w):
    p, k, d = w["p"], w["k"], w["d"]
    require(w["genus"] == 4 and (p, k) == (3, 0) and d in (1, 2, 3, 6),
            "witness outside verification domain")
    # All index-three column Hermite normal forms, independent of the
    # projective orbit enumeration. Deduplicate by actual GL3(Z) maps.
    forms = []
    for a, b, c in ((3, 1, 1), (1, 3, 1), (1, 1, 3)):
        for i in timed(range(a)):
            for j in timed(range(a)):
                for l in timed(range(b)):
                    B = ((a, 0, 0), (i, b, 0), (j, l, c))
                    if admissible(B):
                        G = gram_of(B)
                        if not any(next(isometries(G, H), None) is not None
                                   for H in timed(forms)):
                            forms.append(G)
    require(any(next(isometries(w["G"], G), None) is not None for G in timed(forms)),
            "specified Gram matrix is not in this genus")
    invariant = []
    for G in timed(forms):
        signs = [spin_sign(G, h, d) for h in isometries(G, G)]
        require(signs, "identity isometry missing")
        if all(s == 1 for s in signs):
            invariant.append(G)
    dim = len(invariant) - int(d == 1)
    remaining = invariant.copy()
    for rec in timed(w["supporting_classes"]):
        B = rec["basis_columns_in_U"]
        G = gram_of(B)
        require(admissible(B) and G == rec["gram"], "invalid supporting lattice")
        for i, H in timed(enumerate(remaining)):
            if next(isometries(G, H), None) is not None:
                remaining.pop(i)
                break
        else:
            raise ArithmeticError("duplicate or noncontributing support")
    require(not remaining, "missing contributing class")
    classical = verify_classical(d)
    require(dim == w["lattice_dimension"] and classical == w["classical_dimension"]
            and dim != classical, "independent dimension comparison failed")


def search(log):
    # Lattice-only calibration of the quoted example, not a Hecke test.
    h, a, _ = lattice_side(11, 2, 1)
    log.append(f"genus 4 lattice only: p=11,k=2,d=1, classes={h}, dimension={a}")

    # Start new comparisons at the smallest odd prime and smallest weight.
    # This first block already supplies a verified dimension obstruction.
    p, k = 3, 0
    require(signed_weight_two(9, ()) == 0, "odd-level oldforms not excluded")
    # Strict 2|M|N means every even exact level, not just 4|M. Every
    # excluded odd primitive level divides 9 and would lift to level 9.
    # Hence the FULL S_2(36) is the specified span, with all degeneracy
    # multiplicities intact before imposing either sign.
    for d in timed((1, 2, 3, 6)):
        h, a, supports = lattice_side(p, k, d, keep=True)
        s4 = 1 if d % 2 == 0 else -1
        s9 = -1 if d % p == 0 else 1
        b = signed_weight_two(36, ((4, s4), (9, s9)))
        entry = (f"genus 4 dimension comparison: p=3,k=0,d={d}, "
                 f"classes={h}, lattice={a}, signed classical={b}")
        if a != b:
            w = {
                "genus": 4, "p": p, "k": k, "d": d,
                "G": [[1, 0, 0], [0, 2, 0], [0, 0, 9]],
                "ambient_gram_U": [[1, 0, 0], [0, 1, 0], [0, 0, 2]],
                "supporting_classes": supports,
                "N": 36, "weight": 2, "W4_sign": s4, "W9_sign": s9,
                "lattice_dimension": a, "classical_dimension": b
            }
            verify(w)
            log.append(entry)
            return "counterexample", w, "Unequal dimensions preclude a Hecke isomorphism."
        log.append(entry)
    return "none_found", None, "No dimension obstruction was found in the completed comparisons."


def main():
    log = []
    try:
        status, witness, note = search(log)
    except TimeUp:
        status, witness, note = "none_found", None, "The time limit ended the search before any mismatch was verified."
    except Exception as exc:
        status, witness, note = "error", None, f"Computation failed with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": "; ".join(log) or "no completed case",
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
