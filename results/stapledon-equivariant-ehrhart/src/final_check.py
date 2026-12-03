#!/usr/bin/env python3
"""Gate for results/stapledon-equivariant-ehrhart.

Setting (A. Stapledon, Equivariant Ehrhart theory, arXiv:1003.5875v3, section 4): a finite group G acts linearly on a
lattice M' = M + Z, the projection to Z (the height) being equivariant for the trivial action; P is a G-invariant
lattice polytope of full dimension d at height 1. With chi_mP the permutation character on the lattice points of mP,
    sum_m chi_mP t^m = phi[t] / ((1 - t) det(I - rho t)),   phi[t] = sum_i phi_i t^i in R(G)[[t]],
and (1 - t) det(I - rho t) = det(I - t rho') for the representation rho' on M' (M'_C = M_C + C).
Conjecture 12.2 (page 37): if phi[t] is effective, then phi[1] is a permutation representation.

Claim: G = S3 x C5 and P = join(Q, R) below, of dimension 14. phi[t] is effective, and phi[1](g, z) = 18, 12, 6 for g
the identity, a transposition and a 3-cycle. If phi[1] were the character of a G-set X, then g -> phi[1](g, z) would be
the permutation character of S3 on the z-fixed points of X (ord g is prime to 5), whose sign multiplicity is
(18 - 3*12 + 2*6)/6 = -1 < 0. Contradiction.

The witness (L_Q = Z^3 + Z + Z with coordinates (x, w, h), height h; L_R = {(a, b) in Z^5 + Z^5 : sum a, sum b even},
height (sum a + sum b)/2):
  Q = conv{(0, 1, 1)} u {(-e_i, -1, 1), (u - e_i, -1, 1)}, u = (1, 1, 1); S3 permutes x, C5 acts trivially;
  R = conv(2 f_1, ..., 2 f_10); z rotates both blocks one step, odd elements of S3 swap the blocks;
  P = conv((Q, 0) u (0, R)) in L_Q + L_R with summed height.
The cone over P is the product of the cones over Q and R, so phi_P = phi_Q * phi_R, each factor computed here from
scratch: fixed lattice points of kQ against facet inequalities found here, and fixed lattice points of kR by a
dynamic programme over the cycles of each group element. Multiplicities of all 15 irreducible characters of S3 x C5
are computed in exact cyclotomic arithmetic.
Controls and planted defects: the obstruction inequality holds for every transitive G-set G/H; with C5 acting
trivially on R the obstruction no longer fires; a lower-dimensional Q is rejected; the character table is orthonormal.
Standard library only. Exit 0 only if every check passes.
"""

import sys
import time
from fractions import Fraction
from itertools import combinations, permutations, product

T0 = time.time()
results = []


def check(name, cond):
    results.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


# ---------------------------------------------------------------------------------------------------------------
# Exact linear algebra
# ---------------------------------------------------------------------------------------------------------------
def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    rk, cols = 0, len(M[0]) if M else 0
    for c in range(cols):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def nullvector(rows, n):
    """A nonzero integer vector v with r.v = 0 for all rows (rows span a space of dimension n - 1)."""
    M = [[Fraction(x) for x in r] for r in rows]
    piv = []
    rk = 0
    for c in range(n):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        M[rk] = [a / M[rk][c] for a in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        piv.append(c)
        rk += 1
    free = [c for c in range(n) if c not in piv][0]
    v = [Fraction(0)] * n
    v[free] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -M[i][free]
    den = 1
    for x in v:
        den = den * x.denominator // __import__("math").gcd(den, x.denominator)
    v = [int(x * den) for x in v]
    g = 0
    for x in v:
        g = __import__("math").gcd(g, abs(x))
    return [x // g for x in v]


def facets(V):
    """Facet inequalities a.p <= b (a integer, primitive) of conv(V), V full-dimensional in R^n."""
    n = len(V[0])
    out = set()
    for S in combinations(V, n):
        rows = [list(p) + [-1] for p in S]                 # a.p - b = 0
        if rank(rows) != n:
            continue
        v = nullvector(rows, n + 1)
        a, b = v[:n], v[n]
        vals = [sum(ai * pi for ai, pi in zip(a, p)) - b for p in V]
        if all(x <= 0 for x in vals):
            out.add((tuple(a), b))
        elif all(x >= 0 for x in vals):
            out.add((tuple(-ai for ai in a), -b))
    return sorted(out)


# ---------------------------------------------------------------------------------------------------------------
# The group S3 x C5
# ---------------------------------------------------------------------------------------------------------------
S3 = list(permutations(range(3)))


def sign(p):
    return (-1) ** sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])


def cycles(perm):
    seen, cyc = set(), []
    for s in range(len(perm)):
        if s not in seen:
            c, x = [], s
            while x not in seen:
                seen.add(x)
                c.append(x)
                x = perm[x]
            cyc.append(c)
    return cyc


def ctype(p):
    return {3: "e", 2: "t", 1: "c"}[len(cycles(p))]   # identity, transposition, 3-cycle


# ---------------------------------------------------------------------------------------------------------------
# Q: facets, fixed lattice points of kQ, and phi_Q
# ---------------------------------------------------------------------------------------------------------------
print("The factor Q")
E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
VQ = [(0, 0, 0, 1)] + [tuple(-e for e in ei) + (-1,) for ei in E3] + \
     [tuple(1 - e for e in ei) + (-1,) for ei in E3]                       # (x1, x2, x3, w) at height 1
check("Q is 4-dimensional (full-dimensional in the height-one slice of L_Q)",
      rank([[c - VQ[0][i] for i, c in enumerate(p)] for p in VQ[1:]]) == 4)
FQ = facets(VQ)
print("   %d facets of Q" % len(FQ))


def act_x(s, p):
    """s acts on (x, w) by moving coordinate i of x to position s(i)."""
    x = [0, 0, 0]
    for i in range(3):
        x[s[i]] = p[i]
    return tuple(x) + (p[3],)


check("Q is invariant under S3 permuting x (vertex set preserved)",
      all(sorted(act_x(s, p) for p in VQ) == sorted(VQ) for s in S3))


def count_Q(perm, k):
    """Lattice points (x, w) of kQ with x constant on the cycles of perm."""
    cyc = cycles(perm)
    cnt = 0
    for vals in product(range(-k, k + 1), repeat=len(cyc)):
        x = [0, 0, 0]
        for c, v in zip(cyc, vals):
            for i in c:
                x[i] = v
        for w in range(-k, k + 1):
            p = x + [w]
            if all(sum(ai * pi for ai, pi in zip(a, p)) <= b * k for a, b in FQ):
                cnt += 1
    return cnt


def polymul(a, b, n):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j < n:
                    c[i + j] += x * y
    return c


def det_cycles(cyc_lengths, extra_ones, n):
    """det(I - t A) for a permutation matrix with the given cycle lengths, times (1 - t)^extra_ones, to n terms."""
    d = [1] + [0] * (n - 1)
    for L in cyc_lengths:
        f = [0] * n
        f[0] = 1
        if L < n:
            f[L] = -1
        d = polymul(d, f, n)
    for _ in range(extra_ones):
        d = polymul(d, [1, -1] + [0] * (n - 2), n)
    return d


KQ = {"e": 9, "t": 13, "c": 16}
phiQ = {}
for p in S3:
    t = ctype(p)
    if t in phiQ:
        continue
    K = KQ[t]
    f = [count_Q(p, k) for k in range(K + 1)]
    d = det_cycles([len(c) for c in cycles(p)], 2, K + 1)      # x part, plus w and h
    h = polymul(f, d, K + 1)
    print("   %s: fixed counts %s ...; phi_Q = %s" % (t, f[:6], h))
    phiQ[t] = h
check("phi_Q(identity) = 1 + 4t + 8t^2 + 4t^3 + t^4, zero from t^5 to t^9", phiQ["e"] == [1, 4, 8, 4, 1] + [0] * 5)
check("phi_Q(transposition) = 1 + 2t + 6t^2 + 2t^3 + t^4, zero from t^5 to t^13", phiQ["t"] == [1, 2, 6, 2, 1] + [0] * 9)
check("phi_Q(3-cycle) = 1 + t + 2t^2 + t^3 + t^4, zero from t^5 to t^16", phiQ["c"] == [1, 1, 2, 1, 1] + [0] * 12)
VQ_bad = [p for p in VQ if p != (0, 0, 0, 1)]
check("planted: without its apex Q is not full-dimensional, so it is rejected",
      rank([[c - VQ_bad[0][i] for i, c in enumerate(p)] for p in VQ_bad[1:]]) < 4)

# ---------------------------------------------------------------------------------------------------------------
# R: fixed lattice points of kR by a dynamic programme over cycles, and phi_R
# ---------------------------------------------------------------------------------------------------------------
print("The factor R")


def perm_R(p, j, rotate=True):
    """The permutation of the ten coordinates (a_0..a_4, b_0..b_4) by (p, z^j): rotate both blocks by j, swap the
    blocks if p is odd. Returned as a list: coordinate c goes to perm[c]."""
    out = []
    for c in range(10):
        blk, i = divmod(c, 5)
        i2 = (i + (j if rotate else 0)) % 5
        blk2 = 1 - blk if sign(p) == -1 else blk
        out.append(5 * blk2 + i2)
    return out


def phi_R(perm, K):
    """Fixed lattice points of kR, k = 0..K: x >= 0 constant on cycles, sum x = 2k, both block sums even."""
    cyc = cycles(perm)
    N = 2 * K
    dp = {(0, 0, 0): 1}                                 # (total, parity of block a, parity of block b) -> count
    for c in cyc:
        na = sum(1 for i in c if i < 5)
        nb = len(c) - na
        new = {}
        for (s, pa, pb), cnt in dp.items():
            v = 0
            while s + v * len(c) <= N:
                key = (s + v * len(c), (pa + v * na) % 2, (pb + v * nb) % 2)
                new[key] = new.get(key, 0) + cnt
                v += 1
        dp = new
    return [dp.get((2 * k, 0, 0), 0) for k in range(K + 1)]


def phiR_series(p, j, K=24, rotate=True):
    """phi_R(p, z^j) = (sum_k #fixed points of kR t^k) * det(I - t rho), rho the permutation action on
    L_R (x) C = C^10, so det(I - t rho) is the product over cycles of (1 - t^length)."""
    perm = perm_R(p, j, rotate)
    f = phi_R(perm, K)
    d = det_cycles([len(c) for c in cycles(perm)], 0, K + 1)
    return polymul(f, d, K + 1)


phiR = {}
for p in S3:
    for j in range(5):
        phiR[(p, j)] = phiR_series(p, j)
rows_R = {ctype(p): phiR[(p, 0)] for p in S3}
print("   at (g, 1): %s" % {k: v[:6] for k, v in rows_R.items()})
check("phi_R(identity, 1) = phi_R(3-cycle, 1) = 1 + 20t + 110t^2 + 100t^3 + 25t^4, zero up to t^24",
      rows_R["e"] == [1, 20, 110, 100, 25] + [0] * 20 and rows_R["c"] == rows_R["e"])
check("phi_R(transposition, 1) = 1 + 10t^2 + 5t^4, zero up to t^24", rows_R["t"] == [1, 0, 10, 0, 5] + [0] * 20)
check("phi_R(g, z^j) = 1 for every g and j = 1..4", all(phiR[(p, j)] == [1] + [0] * 24 for p in S3 for j in range(1, 5)))
check("the group action on L_R preserves L_R and the height (block parities and total are permutation-invariant)",
      all(sorted(perm_R(p, j)) == list(range(10)) for p in S3 for j in range(5)))

# ---------------------------------------------------------------------------------------------------------------
# phi_P = phi_Q * phi_R, effectiveness, phi[1]
# ---------------------------------------------------------------------------------------------------------------
print("phi_P = phi_Q * phi_R")
DEG = 9
phiP = {(p, j): polymul(phiQ[ctype(p)][:5], phiR[(p, j)][:5], DEG) for p in S3 for j in range(5)}

# cyclotomic arithmetic in Z[w]/(1 + w + w^2 + w^3 + w^4), basis 1, w, w^2, w^3
def cmul(a, b):
    c = [0] * 7
    for i in range(4):
        for k in range(4):
            c[i + k] += a[i] * b[k]
    for e in (6, 5, 4):                                  # w^4 = -(1 + w + w^2 + w^3), w^5 = 1
        v = c[e]
        c[e] = 0
        if e == 4:
            for i in range(4):
                c[i] -= v
        else:
            c[e - 5] += v
    return c[:4]


def wpow(k):
    k %= 5
    if k == 4:
        return [-1, -1, -1, -1]
    v = [0, 0, 0, 0]
    v[k] = 1
    return v


PSI = {"triv": lambda p: 1, "sign": sign, "std": lambda p: sum(1 for i in range(3) if p[i] == i) - 1}


def inner(phi_vals, a, k):
    """(1/30) sum_{g, j} phi(g, z^j) * conj(psi_a(g) w^{kj}); returns a Fraction if rational, else None."""
    tot = [0, 0, 0, 0]
    for p in S3:
        for j in range(5):
            c = phi_vals[(p, j)] * PSI[a](p)
            w = wpow(-k * j)
            tot = [x + c * y for x, y in zip(tot, w)]
    if tot[1] == tot[2] == tot[3] == 0:
        return Fraction(tot[0], 30)
    return None


# orthonormality of the 15 characters
chars = [(a, k) for a in PSI for k in range(5)]
ortho = True
for (a, k), (b, l) in product(chars, chars):
    vals = {(p, j): None for p in S3 for j in range(5)}
    tot = [0, 0, 0, 0]
    for p in S3:
        for j in range(5):
            c = PSI[a](p) * PSI[b](p)
            tot = [x + c * y for x, y in zip(tot, wpow((k - l) * j))]
    want = 30 if (a, k) == (b, l) else 0
    ortho &= tot == [want, 0, 0, 0]
check("the 15 characters psi_a(g) w^(kj) of S3 x C5 are orthonormal", ortho)

effective = True
table = {}
for i in range(DEG):
    vals = {(p, j): phiP[(p, j)][i] for p in S3 for j in range(5)}
    for a, k in chars:
        m = inner(vals, a, k)
        table[(i, a, k)] = m
        effective &= m is not None and m.denominator == 1 and m >= 0
print("   multiplicities (triv, sign, std) for C5 character k = 1, degrees 0..8:",
      [tuple(int(table[(i, a, 1)]) for a in ("triv", "sign", "std")) for i in range(DEG)])
print("   multiplicities (triv, sign, std) for C5 character k = 0, degrees 0..8:",
      [tuple(int(table[(i, a, 0)]) for a in ("triv", "sign", "std")) for i in range(DEG)])
check("phi[t] is effective: all 15 multiplicities are nonnegative integers in every degree 0..8", effective)
check("phi_P has degree 8 (coefficients 9 and beyond vanish, from the factor degrees 4 + 4)", all(
    all(x == 0 for x in phiQ[ctype(p)][5:]) and all(x == 0 for x in phiR[(p, j)][5:]) for p in S3 for j in range(5)))
check("the run's table: (16, 14, 4) in degree 2 for every nontrivial C5 character",
      all(tuple(table[(2, a, k)] for a in ("triv", "sign", "std")) == (16, 14, 4) for k in range(1, 5)))

phi1 = {(p, j): sum(phiP[(p, j)]) for p in S3 for j in range(5)}
vals_z = {ctype(p): phi1[(p, 1)] for p in S3}
vals_1 = {ctype(p): phi1[(p, 0)] for p in S3}
print("   phi[1] at (g, 1): %s; at (g, z): %s" % (vals_1, vals_z))
check("phi[1](g, 1) = 4608, 192, 1536 (identity, transposition, 3-cycle)", (vals_1["e"], vals_1["t"], vals_1["c"]) == (4608, 192, 1536))
check("phi[1](g, z^j) = 18, 12, 6 for every j = 1..4", all(
    (phi1[(p, j)]) == {"e": 18, "t": 12, "c": 6}[ctype(p)] for p in S3 for j in range(1, 5)))
signmult = Fraction(sum(sign(p) * phi1[(p, 1)] for p in S3), 6)
check("the sign multiplicity of g -> phi[1](g, z) is (18 - 3*12 + 2*6)/6 = -1", signmult == -1)

# ---------------------------------------------------------------------------------------------------------------
# Controls for the obstruction
# ---------------------------------------------------------------------------------------------------------------
print("Controls")
G = [(p, j) for p in S3 for j in range(5)]


def gmul(x, y):
    (p, j), (q, k) = x, y
    return (tuple(p[q[i]] for i in range(3)), (j + k) % 5)


def subgroups():
    subs = set()
    for a, b in product(G, G):
        H = {(tuple(range(3)), 0)}
        frontier = [a, b]
        while frontier:
            x = frontier.pop()
            if x not in H:
                H.add(x)
                frontier += [gmul(x, y) for y in list(H)] + [gmul(y, x) for y in list(H)]
        subs.add(frozenset(H))
    return subs


SUBS = subgroups()
ok = True
for H in SUBS:
    cosets = {frozenset(gmul(g, h) for h in H) for g in G}
    def fix(x):
        return sum(1 for C in cosets if frozenset(gmul(x, c) for c in C) == C)
    s = sum(sign(p) * fix((p, 1)) for p in S3)
    ok &= s >= 0 and s % 6 == 0
check("for every transitive G-set G/H (%d subgroups H), sum_g sign(g) #Fix(g, z) is a nonnegative multiple of 6"
      % len(SUBS), ok and len(SUBS) == 12)

phiR_triv = {(p, j): phiR_series(p, j, rotate=False) for p in S3 for j in range(5)}
phi1_bad = {(p, j): sum(polymul(phiQ[ctype(p)][:5], phiR_triv[(p, j)][:5], DEG)) for p in S3 for j in range(5)}
s_bad = Fraction(sum(sign(p) * phi1_bad[(p, 1)] for p in S3), 6)
check("planted: with C5 acting trivially on R, phi[1](g, z) = phi[1](g, 1) and the obstruction no longer fires",
      s_bad >= 0 and all(phi1_bad[(p, 1)] == phi1[(p, 0)] for p in S3))

print("%d of %d checks passed" % (sum(results), len(results)))
sys.exit(0 if all(results) else 1)
