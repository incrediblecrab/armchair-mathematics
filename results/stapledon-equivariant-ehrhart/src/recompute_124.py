"""Independent recomputation of the f011 witness family: P = E (+) Q(w), E the cube [-1,1]^3 in the parity
lattice N = {x = y = z mod 2}, sigma negating x, Q(w) the simplex on the images of the basis vectors in
Z^(n+1)/Zw.  Standard library only.  Three independent pieces:
  (1) h*_Q by the box formula and by stars-and-bars counting of kQ from the inequality description;
  (2) the cube counts (all points and sigma-fixed points of mE) by brute force;
  (3) the free-sum count  #(mP)^g = sum_r shell_g(r) * L_Q(m - r)  checked against brute-force counting with
      facets found by exhaustive search over vertex subsets, on a small analogue (w = (2,1,1)) for m <= 3.
Then phi(1), phi(sigma) are computed as power series up to degree 60, and the trivial multiplicities listed."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def box_hstar(w):
    W = sum(w)
    h = [0] * (len(w) + 1)
    for k in range(W):
        s = sum((k * x) % W for x in w)
        assert s % W == 0
        h[s // W] += 1
    while h and h[-1] == 0:
        h.pop()
    return h


def LQ(wb, k):
    """#(kQ cap Z^n) for Q = conv(e_1..e_n, -wb), wb the basis weights (the eliminated vertex has weight 1).
    v in kQ iff T := k - sum v >= 0 and W v_j + wb_j T >= 0 for all j (W = 1 + sum wb)."""
    n, W = len(wb), 1 + sum(wb)
    tot = 0
    T = 0
    while True:
        lows = [-((x * T) // W) for x in wb]  # ceil(-x T / W)
        rest = k - T - sum(lows)
        if T > W * (k + n + 1) and rest < 0:
            break
        if rest >= 0:
            tot += comb(rest + n - 1, n - 1)
        T += 1
    return tot


def series_mul(a, b, N):
    c = [0] * (N + 1)
    for i, x in enumerate(a[: N + 1]):
        if x:
            for j, y in enumerate(b[: N + 1 - i]):
                c[i + j] += x * y
    return c


def poly_pow(p, e, N):
    r = [1]
    for _ in range(e):
        r = series_mul(r, p, N)
    return r


def cube_count(m, fixed):
    """Lattice points of N in [-m,m]^3, brute force (fixed: x = 0)."""
    c = 0
    for x in range(-m, m + 1):
        if fixed and x != 0:
            continue
        for y in range(-m, m + 1):
            for z in range(-m, m + 1):
                if (x - y) % 2 == 0 and (x - z) % 2 == 0:
                    c += 1
    return c


def phis(wfull, N=60):
    wfull = sorted(wfull, reverse=True)
    assert wfull[-1] == 1
    wb = wfull[:-1]  # eliminate one weight-1 coordinate
    n = len(wb)
    d = 3 + n
    # (1) h*_Q two ways
    hb = box_hstar(wfull)
    L = [LQ(wb, k) for k in range(N + 1)]
    hc = series_mul(L, poly_pow([1, -1], n + 1, N), N)
    assert hc[: len(hb)] == hb and all(x == 0 for x in hc[len(hb):]), "h*_Q mismatch"
    # (2) cube cumulative counts by brute force, then shells
    M0 = 12
    cum1 = [cube_count(m, False) for m in range(M0 + 1)]
    cums = [cube_count(m, True) for m in range(M0 + 1)]
    assert all(cum1[m] == (m + 1) ** 3 + m ** 3 for m in range(M0 + 1))
    assert all(cums[m] == (2 * (m // 2) + 1) ** 2 for m in range(M0 + 1))
    c1 = [(m + 1) ** 3 + m ** 3 for m in range(N + 1)]
    cs = [(2 * (m // 2) + 1) ** 2 for m in range(N + 1)]
    sh1 = [c1[0]] + [c1[m] - c1[m - 1] for m in range(1, N + 1)]
    shs = [cs[0]] + [cs[m] - cs[m - 1] for m in range(1, N + 1)]
    # (3) free sum: lattice points of mP fixed by g
    E1 = series_mul(sh1, L, N)
    Es = series_mul(shs, L, N)
    det1 = poly_pow([1, -1], d + 1, N)
    dets = series_mul([1, 1], poly_pow([1, -1], d, N), N)
    p1 = series_mul(E1, det1, N)
    ps = series_mul(Es, dets, N)
    return d, hb, p1, ps


def facets(verts):
    dim = len(verts[0])
    out = set()
    for S in combinations(range(len(verts)), dim):
        # hyperplane a.x = 1 through the points (origin is interior, so b != 0 and we may normalise b = 1)
        A = [[F(c) for c in verts[i]] + [F(1)] for i in S]
        # Gaussian elimination
        m = [row[:] for row in A]
        r = 0
        piv = []
        for c in range(dim):
            p = next((i for i in range(r, dim) if m[i][c] != 0), None)
            if p is None:
                continue
            m[r], m[p] = m[p], m[r]
            for i in range(dim):
                if i != r and m[i][c] != 0:
                    f = m[i][c] / m[r][c]
                    m[i] = [a - f * b for a, b in zip(m[i], m[r])]
            piv.append(c)
            r += 1
        if r < dim:
            continue
        a = [F(0)] * dim
        for i, c in enumerate(piv):
            a[c] = m[i][dim] / m[i][c]
        if all(sum(x * y for x, y in zip(a, v)) <= 1 for v in verts):
            out.add(tuple(a))
    return list(out)


def small_check():
    # cube in (p,q,s) coordinates: x = p, y = p + 2q, z = p + 2s
    cube = []
    for ex, ey, ez in product((1, -1), repeat=3):
        cube.append((ex, (ey - ex) // 2, (ez - ex) // 2))
    wb = [2, 1]
    qv = [(1, 0), (0, 1), (-2, -1)]
    verts = [c + (0, 0) for c in cube] + [(0, 0, 0) + q for q in qv]
    fac = facets(verts)
    L = [LQ(wb, k) for k in range(6)]
    c1 = [(m + 1) ** 3 + m ** 3 for m in range(6)]
    cs = [(2 * (m // 2) + 1) ** 2 for m in range(6)]
    sh1 = [c1[0]] + [c1[m] - c1[m - 1] for m in range(1, 6)]
    shs = [cs[0]] + [cs[m] - cs[m - 1] for m in range(1, 6)]
    for m in range(4):
        b1 = bs = 0
        R = range(-3 * m - 1, 3 * m + 2)
        for pt in product(R, repeat=5):
            if all(sum(a * x for a, x in zip(f, pt)) <= m for f in fac):
                b1 += 1
                if pt[0] == 0:
                    bs += 1
        f1 = sum(sh1[r] * L[m - r] for r in range(m + 1))
        fs = sum(shs[r] * L[m - r] for r in range(m + 1))
        print(f"small analogue m={m}: brute (all, fixed) = ({b1}, {bs}); free-sum formula = ({f1}, {fs})")
        assert (b1, bs) == (f1, fs)
    print(f"small analogue: {len(fac)} facets (expected 6 * 3 = 18)")


small_check()
for w in [(6,) + (1,) * 14, (8, 2) + (1,) * 30]:
    d, hb, p1, ps = phis(w)
    print(f"\nw = {w}: dim P = {d}, h*_Q = {hb} (sum {sum(hb)})")
    top = max(i for i in range(len(p1)) if p1[i] or ps[i])
    print(f"phi(1)     = {p1[:top + 1]}")
    print(f"phi(sigma) = {ps[:top + 1]}")
    print(f"phi_i = 0 at both elements for {top + 1} <= i <= {len(p1) - 1}: {all(p1[i] == 0 and ps[i] == 0 for i in range(top + 1, len(p1)))}")
    triv = [(p1[i] + ps[i]) for i in range(top + 1)]
    assert all(x % 2 == 0 for x in triv)
    triv = [x // 2 for x in triv]
    sign = [(p1[i] - ps[i]) // 2 for i in range(top + 1)]
    print(f"trivial multiplicities = {triv}")
    print(f"sign multiplicities    = {sign}")
    print(f"degrees with h*_i > 0 and trivial multiplicity 0: {[i for i in range(top + 1) if p1[i] > 0 and triv[i] == 0]}")
