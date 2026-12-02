#!/usr/bin/env python3
"""Gate for results/garsia-haiman-distributive-lattice (A. Khoroshkin, I. Makedonskyi, arXiv:2611.02749v1, Conjecture 1.2).

Conjecture 1.2: for every N the Garsia-Haiman modules GH_lambda, lambda |- N, generate a distributive lattice of
subspaces of C[x1, y1, ..., xN, yN] (equivalently, there is a bihomogeneous basis with every GH_lambda spanned by a
subset of it). GH_lambda is the span of all partial derivatives of Delta_lambda = det(x_i^{a_c} y_i^{b_c}), with
cells (a, b), 0 <= b < l(lambda), 0 <= a < lambda_b (Notation 2.1).

Witness: N = 6, bidegree (2, 1), X = GH_(5,1), Y = GH_(3,3), Z = GH_(2,2,2):
dim X n (Y + Z) = 40 but dim (X n Y) + (X n Z) = 31, so the lattice is not distributive.

Two independent methods for the witness:
  A. components built row by row (one derivative operator at a time, from the 720 terms of Delta), exact integer
     echelon forms written here, intersections by the Zassenhaus algorithm;
  B. components built column by column (one target monomial at a time, from cell assignments), exact linear algebra by
     sympy's DomainMatrix over QQ (rank, rref, nullspace).
Controls (method A): dim GH_lambda = N! for N = 3, 4; no failing triple at N = 4 in any bidegree; N!/2 for the pairs of
Theorem D / the N!/k theorem at N = 4; at N = 6, bidegree (2, 1), no failing triple within the two-row shapes
(Theorem C), within the hooks, or within any family obtained from one lambda |- 7 by removing corners (Theorem 6.2 of
arXiv:2611.09638); every vector is killed by sum_i d_xi^a d_yi^b (diagonal harmonics); conjugation symmetry.
Planted defects: a non-diagram cell set fails the harmonic test, a sign error breaks dim = N!, and the distributivity
test flags three lines in a plane. Exit 0 only if every check passes.
"""
import sys
import time
from itertools import permutations, combinations
from math import factorial, gcd

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


def partitions(n, maxp=None):
    maxp = n if maxp is None else maxp
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


def cells(lam):
    """Notation 2.1: row b has lambda_b cells (a, b), 0 <= a < lambda_b; cell (a, b) is the monomial x^a y^b."""
    return [(a, b) for b, row in enumerate(lam) for a in range(row)]


def conjugate(lam):
    return tuple(sum(1 for r in lam if r > i) for i in range(lam[0])) if lam else ()


def degrees(cs):
    return sum(a for a, b in cs), sum(b for a, b in cs)


def compositions(total, parts, caps=None):
    """All tuples of `parts` nonnegative integers summing to total (entry i at most caps[i] if caps given)."""
    if parts == 0:
        if total == 0:
            yield ()
        return
    top = total if caps is None else min(total, caps[0])
    for v in range(top + 1):
        for r in compositions(total - v, parts - 1, None if caps is None else caps[1:]):
            yield (v,) + r


# ---------------------------------------------------------------------------------------------------------------
# Method A: construction row by row, integer echelon forms, Zassenhaus intersections
# ---------------------------------------------------------------------------------------------------------------
def sign_by_cycles(p):
    s, p, seen = 1, list(p), [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                length += 1
            if length % 2 == 0:
                s = -s
    return s


def delta_terms(cs, sign=sign_by_cycles):
    """Delta = sum over bijections rows -> cells of sign * prod_i x_i^{a} y_i^{b}: list of (exponent vector, sign)."""
    n = len(cs)
    out = []
    for s in permutations(range(n)):
        ex = tuple(cs[s[i]][0] for i in range(n)) + tuple(cs[s[i]][1] for i in range(n))
        out.append((ex, sign(s)))
    return out


def falling(g, b):
    r = 1
    for gi, bi in zip(g, b):
        r *= factorial(gi) // factorial(bi)
    return r


def rows_A(cs, p, q, sign=sign_by_cycles):
    """For each derivative operator alpha (indexed by what it removes), the coefficient dict of d^alpha Delta in
    bidegree (p, q). Returned as a list of dicts monomial -> integer."""
    n = len(cs)
    nx, ny = degrees(cs)
    if p > nx or q > ny:
        return []
    rows = {}
    for g, s in delta_terms(cs, sign):
        for bx in compositions(p, n, g[:n]):
            for by in compositions(q, n, g[n:]):
                b = bx + by
                alpha = tuple(gi - bi for gi, bi in zip(g, b))
                d = rows.setdefault(alpha, {})
                d[b] = d.get(b, 0) + s * falling(g, b)
    return [{k: v for k, v in r.items() if v} for r in rows.values()]


class Echelon:
    """Row echelon form over Q kept as primitive integer vectors (dicts index -> int); pivot = least index."""

    def __init__(self):
        self.rows = {}

    def reduce(self, v):
        v = dict(v)
        for piv in sorted(self.rows):
            c = v.get(piv)
            if not c:
                continue
            r = self.rows[piv]
            a = r[piv]
            nv = {}
            for k in set(v) | set(r):
                x = a * v.get(k, 0) - c * r.get(k, 0)
                if x:
                    nv[k] = x
            v = nv
            if not v:
                return v
            g = 0
            for x in v.values():
                g = gcd(g, x)
            if g > 1:
                v = {k: x // g for k, x in v.items()}
        return v

    def add(self, v):
        v = self.reduce(v)
        if not v:
            return False
        g = 0
        for x in v.values():
            g = gcd(g, x)
        self.rows[min(v)] = {k: x // g for k, x in v.items()}
        return True

    def dim(self):
        return len(self.rows)

    def vectors(self):
        return list(self.rows.values())


def span_A(vecs):
    e = Echelon()
    for v in vecs:
        e.add(v)
    return e


def sum_A(*spaces):
    return span_A([v for s in spaces for v in s.vectors()])


def meet_A(X, Y, ncoords):
    """Zassenhaus: echelon form of rows (u | u), u in X, and (v | 0), v in Y; with the left block first, rows whose
    pivot lies in the right block have zero left block, and their right blocks form a basis of X n Y."""
    e = Echelon()
    for u in X.vectors():
        w = dict(u)
        w.update({k + ncoords: x for k, x in u.items()})
        e.add(w)
    for v in Y.vectors():
        e.add(dict(v))
    out = Echelon()
    for piv, r in e.rows.items():
        if piv >= ncoords:
            out.add({k - ncoords: x for k, x in r.items()})
    return out


def index_monomials(n, p, q):
    mons = [bx + by for bx in compositions(p, n) for by in compositions(q, n)]
    return {m: i for i, m in enumerate(mons)}, mons


def component_A(cs, p, q, idx, sign=sign_by_cycles):
    return span_A([{idx[m]: x for m, x in r.items()} for r in rows_A(cs, p, q, sign)])


def distributive_defect_A(X, Y, Z, nc):
    lhs = meet_A(X, sum_A(Y, Z), nc).dim()
    rhs = sum_A(meet_A(X, Y, nc), meet_A(X, Z, nc)).dim()
    return lhs, rhs


# ---------------------------------------------------------------------------------------------------------------
# Method B: construction column by column, sympy DomainMatrix over QQ
# ---------------------------------------------------------------------------------------------------------------
def sign_by_inversions(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1


def matrix_B(cs, p, q, mons):
    """Entry (alpha, gamma) = coefficient of the monomial gamma in d^alpha Delta. For each target monomial gamma and
    each bijection rows -> cells with cell >= gamma in every row, alpha = cell - gamma contributes
    sign * prod (cell)!/(gamma)!. Rows are collected per alpha."""
    n = len(cs)
    col = {m: j for j, m in enumerate(mons)}
    bij = [(s, sign_by_inversions(s)) for s in permutations(range(n))]
    rows = {}
    for gam in mons:
        j = col[gam]
        for s, sg in bij:
            alpha = []
            coef = sg
            okay = True
            for i in range(n):
                a, b = cs[s[i]]
                da, db = a - gam[i], b - gam[n + i]
                if da < 0 or db < 0:
                    okay = False
                    break
                alpha.append((da, db))
                coef *= (factorial(a) // factorial(gam[i])) * (factorial(b) // factorial(gam[n + i]))
            if not okay:
                continue
            key = tuple(x for x, _ in alpha) + tuple(y for _, y in alpha)
            r = rows.setdefault(key, [0] * len(mons))
            r[j] += coef
    return [r for r in rows.values() if any(r)]


def run_method_B(shapes, p, q, n):
    import sympy
    from sympy import QQ
    from sympy.polys.matrices import DomainMatrix
    print("      method B uses sympy", sympy.__version__, flush=True)
    _, mons = index_monomials(n, p, q)
    ncols = len(mons)
    basis = {}
    for lam in shapes:
        rows = matrix_B(cells(lam), p, q, mons)
        M = DomainMatrix([[QQ(x) for x in r] for r in rows], (len(rows), ncols), QQ)
        R, piv = M.rref()
        basis[lam] = DomainMatrix(R.to_list()[:len(piv)], (len(piv), ncols), QQ)
    return basis, ncols


def B_rank(*mats):
    from sympy.polys.matrices import DomainMatrix
    M = mats[0]
    for m in mats[1:]:
        M = M.vstack(m)
    return M.rank()


def B_meet(A, Bm):
    """Basis (as rows) of rowspace(A) n rowspace(B): nullspace of [A; B]^T gives (c, d) with cA + dB = 0, and cA spans
    the intersection. Checked: every returned null vector is in the kernel, and the nullity is right."""
    from sympy import QQ
    from sympy.polys.matrices import DomainMatrix
    S = A.vstack(Bm)
    N = S.transpose().nullspace()
    ra = A.shape[0]
    nullity = S.shape[0] - S.rank()
    assert N.shape[0] == nullity
    assert all(x == 0 for row in (N * S).to_list() for x in row)
    C = DomainMatrix([row[:ra] for row in N.to_list()], (N.shape[0], ra), QQ)
    return C * A


# ---------------------------------------------------------------------------------------------------------------
print("arXiv:2611.02749v1, Conjecture 1.2: the Garsia-Haiman modules for lambda |- N generate a distributive lattice")
N, P, Q = 6, 2, 1
X, Y, Z = (5, 1), (3, 3), (2, 2, 2)
idx6, mons6 = index_monomials(N, P, Q)
nc6 = len(mons6)
print("ambient bidegree (2,1) monomials in 6+6 variables:", nc6, flush=True)

# --- method A: all component dimensions, and the witness ---
compA = {lam: component_A(cells(lam), P, Q, idx6) for lam in partitions(N)}
dimsA = {lam: compA[lam].dim() for lam in compA}
print("method A dims:", dimsA, flush=True)
expected_dims = {(6,): 0, (5, 1): 40, (4, 2): 59, (4, 1, 1): 40, (3, 3): 55, (3, 2, 1): 59, (3, 1, 1, 1): 40,
                 (2, 2, 2): 35, (2, 2, 1, 1): 31, (2, 1, 1, 1, 1): 0, (1, 1, 1, 1, 1, 1): 0}
check("A: bidegree (2,1) dimensions of GH_lambda, lambda |- 6, are " + str(list(expected_dims.values())),
      dimsA == expected_dims)
XY = meet_A(compA[X], compA[Y], nc6)
XZ = meet_A(compA[X], compA[Z], nc6)
YZ = sum_A(compA[Y], compA[Z])
lhsA = meet_A(compA[X], YZ, nc6).dim()
rhsA = sum_A(XY, XZ).dim()
print("method A: dim X=%d Y=%d Z=%d  Y+Z=%d  XnY=%d  XnZ=%d  Xn(Y+Z)=%d  (XnY)+(XnZ)=%d"
      % (compA[X].dim(), compA[Y].dim(), compA[Z].dim(), YZ.dim(), XY.dim(), XZ.dim(), lhsA, rhsA), flush=True)
check("A: dim GH(5,1) n (GH(3,3) + GH(2,2,2)) = 40 in bidegree (2,1)", lhsA == 40)
check("A: dim (GH(5,1) n GH(3,3)) + (GH(5,1) n GH(2,2,2)) = 31 in bidegree (2,1)", rhsA == 31)
check("A: X n (Y+Z) = X here (dim 40 = dim X), so all of GH(5,1)_(2,1) lies in GH(3,3) + GH(2,2,2)", lhsA == dimsA[X])

# --- method B: same quantities, independent construction and sympy linear algebra ---
bas, ncB = run_method_B([X, Y, Z], P, Q, N)
dX, dY, dZ = (bas[l].shape[0] for l in (X, Y, Z))
dYZ = B_rank(bas[Y], bas[Z])
dXYZ = B_rank(bas[X], bas[Y], bas[Z])
lhsB = dX + dYZ - dXYZ                     # dim X n (Y+Z) = dim X + dim(Y+Z) - dim(X+Y+Z)
MXY, MXZ = B_meet(bas[X], bas[Y]), B_meet(bas[X], bas[Z])
rhsB = B_rank(MXY, MXZ)
print("method B: dim X=%d Y=%d Z=%d  Y+Z=%d  XnY=%d  XnZ=%d  Xn(Y+Z)=%d  (XnY)+(XnZ)=%d"
      % (dX, dY, dZ, dYZ, MXY.rank(), MXZ.rank(), lhsB, rhsB), flush=True)
check("B: dims of X, Y, Z are 40, 55, 35 (independent construction)", (dX, dY, dZ) == (40, 55, 35))
check("B: dim X n (Y+Z) = 40 and dim (XnY)+(XnZ) = 31", (lhsB, rhsB) == (40, 31))
check("A and B agree on dim(XnY), dim(XnZ), dim(Y+Z)", (XY.dim(), XZ.dim(), YZ.dim()) == (MXY.rank(), MXZ.rank(), dYZ))


def same_space(EA, MB):
    """The method A echelon space equals the method B rowspace (rank of the union equals both ranks)."""
    from sympy import QQ
    from sympy.polys.matrices import DomainMatrix
    rowsA = []
    for v in EA.vectors():
        r = [QQ(0)] * nc6
        for k, x in v.items():
            r[k] = QQ(x)
        rowsA.append(r)
    if not rowsA:
        return MB.shape[0] == 0
    MA = DomainMatrix(rowsA, (len(rowsA), nc6), QQ)
    return MA.rank() == MB.rank() == B_rank(MA, MB)


check("A and B give the same subspaces GH(5,1), GH(3,3), GH(2,2,2) in bidegree (2,1)",
      all(same_space(compA[l], bas[l]) for l in (X, Y, Z)))
check("B: monomial order of method A and B coincide (sanity for the comparison)", ncB == nc6)

# --- diagonal harmonics: every vector of the three components is killed by sum_i d_xi^a d_yi^b ---


def apply_power_op(vec, mons, n, a, b):
    out = {}
    for k, c in vec.items():
        m = mons[k]
        for i in range(n):
            ex, ey = m[i], m[n + i]
            if ex >= a and ey >= b:
                nm = list(m)
                nm[i] -= a
                nm[n + i] -= b
                coef = c * (factorial(ex) // factorial(ex - a)) * (factorial(ey) // factorial(ey - b))
                t = tuple(nm)
                out[t] = out.get(t, 0) + coef
    return {k: v for k, v in out.items() if v}


ops = [(1, 0), (0, 1), (2, 0), (1, 1)]
check("every basis vector of the 8 nonzero components is killed by sum_i d_xi^a d_yi^b for (a,b) in "
      + str(ops), all(not apply_power_op(v, mons6, N, a, b) for lam in compA for v in compA[lam].vectors()
                      for a, b in ops))

# --- conjugation symmetry: GH of the conjugate shape is the x<->y swap, so dim_(1,2)(lambda') = dim_(2,1)(lambda) ---
idx12, _ = index_monomials(N, 1, 2)
check("dim of bidegree (1,2) of GH(conjugate) equals dim of bidegree (2,1) of GH(lambda) for (5,1), (3,3), (2,2,2)",
      all(component_A(cells(conjugate(l)), 1, 2, idx12).dim() == dimsA[l] for l in (X, Y, Z)))

# --- controls at N = 6, bidegree (2,1): families the paper or later work proves distributive ---
nonzero = [l for l in compA if dimsA[l]]


def failing_triples(fam):
    gens = [((l,), compA[l]) for l in fam]
    for l1, l2 in combinations(fam, 2):
        gens.append(((l1, l2), meet_A(compA[l1], compA[l2], nc6)))
    bad = []
    for name, G in gens:
        if not G.dim():
            continue
        for y, z in combinations(fam, 2):
            l, r = distributive_defect_A(G, compA[y], compA[z], nc6)
            if l != r:
                bad.append((name, y, z, l, r))
    return bad


two_row = [l for l in nonzero if len(l) <= 2]
hooks = [l for l in nonzero if all(x == 1 for x in l[1:])]
print("two-row shapes:", two_row, " hooks:", hooks, flush=True)
check("control (Theorem C): no failing triple among the two-row shapes at N=6, bidegree (2,1)",
      not failing_triples(two_row))
check("control (hooks, known by [ARR],[Arm] per page 4): no failing triple among the hooks at N=6, bidegree (2,1)",
      not failing_triples(hooks))


def corner_family(lam):
    out = []
    for i in range(len(lam)):
        if i == len(lam) - 1 or lam[i] > lam[i + 1]:
            mu = list(lam)
            mu[i] -= 1
            out.append(tuple(x for x in mu if x))
    return out


fams = [corner_family(l) for l in partitions(7)]
fams = [[m for m in f if dimsA[m]] for f in fams]
fams = [f for f in fams if len(f) >= 2]
print("corner families from lambda |- 7 with at least two nonzero members:", fams, flush=True)
check("control (Theorem 6.2 of arXiv:2611.09638): no failing triple within any corner family from lambda |- 7",
      all(not failing_triples(f) for f in fams))
check("the witness shapes (5,1), (3,3), (2,2,2) do not all lie in one corner family", not any(
    set([X, Y, Z]) <= set(corner_family(l)) for l in partitions(7)))

# --- controls at N = 3, 4 over all bidegrees ---


def all_components(lam, sign=sign_by_cycles):
    cs = cells(lam)
    nx, ny = degrees(cs)
    n = len(cs)
    comps = {}
    for p in range(nx + 1):
        for q in range(ny + 1):
            idx, _ = index_monomials(n, p, q)
            comps[(p, q)] = component_A(cs, p, q, idx, sign)
    return comps


small = {n: {lam: all_components(lam) for lam in partitions(n)} for n in (3, 4)}
check("control (Haiman): dim GH_lambda = N! for every lambda |- 3 and |- 4",
      all(sum(c.dim() for c in small[n][lam].values()) == factorial(n) for n in small for lam in small[n]))

bidegs4 = sorted({bd for lam in small[4] for bd in small[4][lam]})
fails4 = 0
for bd in bidegs4:
    nc = len(index_monomials(4, *bd)[1])
    present = [lam for lam in small[4] if bd in small[4][lam] and small[4][lam][bd].dim()]
    for x in present:
        for y, z in combinations(present, 2):
            l, r = distributive_defect_A(small[4][x][bd], small[4][y][bd], small[4][z][bd], nc)
            fails4 += (l != r)
check("control (computer check for N <= 5 on page 4): no failing triple X, Y, Z at N=4 in any of %d bidegrees"
      % len(bidegs4), fails4 == 0)


def total_meet(n, l1, l2):
    t = 0
    for bd in small[n][l1]:
        if bd in small[n][l2]:
            nc = len(index_monomials(n, *bd)[1])
            t += meet_A(small[n][l1][bd], small[n][l2][bd], nc).dim()
    return t


pairs = [corner_family(l) for l in partitions(5)]
pairs = [f for f in pairs if len(f) == 2]
vals = [total_meet(4, *f) for f in pairs]
print("N!/2 pairs at N=4:", pairs, "->", vals, flush=True)
check("control (Theorem D, N!/k theorem): dim GH(mu1) n GH(mu2) = 4!/2 = 12 for all %d corner pairs from lambda |- 5"
      % len(pairs), vals == [12] * len(pairs) and len(pairs) == 5)

# --- planted defects ---
bad_cells = [(0, 0), (1, 0), (3, 0)]           # not a diagram: (2,0) is missing
idxb, monsb = index_monomials(3, 2, 0)
Eb = component_A(bad_cells, 2, 0, idxb)
check("planted: a non-diagram cell set (0,0),(1,0),(3,0) fails the harmonic test",
      any(apply_power_op(v, monsb, 3, 1, 0) for v in Eb.vectors()))


def broken_sign(p):
    return 1 if p == (1, 0, 2) else sign_by_cycles(p)


tot = sum(c.dim() for c in all_components((2, 1), broken_sign).values())
check("planted: one wrong sign in Delta_(2,1) breaks dim = 3! (got %d)" % tot, tot != 6)
l1 = span_A([{0: 1}])
l2 = span_A([{1: 1}])
l3 = span_A([{0: 1, 1: 1}])
check("planted: three lines in a plane are flagged (X n (Y+Z) = 1, (XnY)+(XnZ) = 0)",
      distributive_defect_A(l3, l1, l2, 2) == (1, 0))
check("planted: coordinate subspaces of Q^3 pass the same test",
      distributive_defect_A(span_A([{0: 1}, {1: 1}]), span_A([{1: 1}, {2: 1}]), span_A([{0: 1}, {2: 1}]), 3)
      == (2, 2))

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
