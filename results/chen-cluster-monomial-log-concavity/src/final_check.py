#!/usr/bin/env python3
"""Gate for results/chen-cluster-monomial-log-concavity.

Setting (Z. Chen, arXiv:2601.21496v1): coefficient-free cluster algebras over Q; a cluster monomial is log-concave if its
Laurent expansion in the initial cluster satisfies c_a^2 >= c_{a-e_j} c_{a+e_j} for all a, j (Definition 3.1, 3.5),
the initial seed being any seed (page 5). Conjecture 5.11(1) (page 22): the cluster monomials of type A_n, n >= 4,
are log-concave and unimodal.

Claim: type A7. Initial seed: the decagon triangulation (a, b, c, d, e, f, z) = (p04, p13, p14, p68, p06, p08, p05)
(boundary edges 1). M = p29 * p37^14 (diagonals 29 and 37 do not cross). The slice [a^-6 b^7 c^-8 d^-14 e^13 f^0] M
is 189189 z^-9 + 93522 z^-8 + 48048 z^-7, and 93522^2 - 189189*48048 = -343788588 < 0.

Route A (polygon model): all 35 diagonals by Ptolemy flips with exact Laurent division; the full product M.
Route B (seed mutation, no polygon): Fomin-Zelevinsky mutation of (x, B0) along 2, 0, 1, 6, 4, 2, 3, 5 (0-indexed),
B0 the quiver of the triangulation; the three slice coefficients by a multinomial enumeration over the 12 terms of
p37, without forming the product.
Controls: every cluster variable is log-concave in this seed (CHS24, Theorem 4.2); M is log-concave in a fan seed
(Chen, arXiv:2610.09312v3, Theorem 1.3); the slice is unimodal (unimodality is not refuted); B0 is mutation-equivalent
to a path quiver. Planted defects: a perturbed Laurent polynomial breaks the exchange relation; a wrong value breaks
the slice inequality. Standard library only. Exit 0 only if every check passes.
"""

import sys
import time
from collections import deque
from math import factorial

T0 = time.time()
results = []


def check(name, cond):
    results.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


n = 7
N = 10
ZERO = tuple([0] * n)


def mul(p, q):
    r = {}
    for a, c in p.items():
        for b, e in q.items():
            k = tuple(x + y for x, y in zip(a, b))
            r[k] = r.get(k, 0) + c * e
    return {k: v for k, v in r.items() if v}


def add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}


def exact_div(Num, Den):
    """Exact division of Laurent polynomials (lex order on Z^n is a group order)."""
    Q, R = {}, dict(Num)
    ld = max(Den)
    while R:
        lt = max(R)
        qe = tuple(x - y for x, y in zip(lt, ld))
        c, rem = divmod(R[lt], Den[ld])
        if rem:
            return None
        Q[qe] = Q.get(qe, 0) + c
        for b, e in Den.items():
            k = tuple(x + y for x, y in zip(qe, b))
            R[k] = R.get(k, 0) - c * e
            if R[k] == 0:
                del R[k]
    return Q


def var(i):
    return {tuple(1 if j == i else 0 for j in range(n)): 1}


def log_concave_violations(M):
    out = []
    for a, ca in M.items():
        for j in range(n):
            b = list(a); b[j] += 1; b = tuple(b)
            g = list(a); g[j] += 2; g = tuple(g)
            cb, cg = M.get(b, 0), M.get(g, 0)
            if cg and cb * cb < ca * cg:
                out.append((b, j))
    return out


# ---------------------------------------------------------------------------------------------------------------
# Route A: polygon model
# ---------------------------------------------------------------------------------------------------------------
def crosses(d, e):
    (a, b), (c, d2) = d, e
    return (a < c < b < d2) or (c < a < d2 < b)


def sides():
    return {(i, i + 1) for i in range(N - 1)} | {(0, N - 1)}


def apexes(tr, d):
    a, c = d
    E = set(tr) | sides()
    ap = [v for v in range(N) if v not in d and (min(a, v), max(a, v)) in E and (min(c, v), max(c, v)) in E]
    return [v for v in ap if a < v < c], [v for v in ap if not a < v < c]


def ptolemy_polys(T):
    P = {d: var(i) for i, d in enumerate(T)}

    def val(u, v):
        u, v = min(u, v), max(u, v)
        if (u, v) in sides():
            return {ZERO: 1}
        return P[(u, v)]
    seen = {frozenset(T)}
    todo = [frozenset(T)]
    while todo:
        tr = todo.pop()
        for d in tr:
            ins, outs = apexes(tr, d)
            b, e = ins[0], outs[0]
            nd = (min(b, e), max(b, e))
            if nd not in P:
                a, c = d
                P[nd] = exact_div(add(mul(val(a, b), val(c, e)), mul(val(a, e), val(b, c))), P[d])
            nt = frozenset((tr - {d}) | {nd})
            if nt not in seen:
                seen.add(nt)
                todo.append(nt)
    return P


T = [(0, 4), (1, 3), (1, 4), (6, 8), (0, 6), (0, 8), (0, 5)]
print("Route A: the polygon model")
PA = ptolemy_polys(T)
check("all 35 diagonals of the decagon are reached and every Ptolemy division is exact",
      len(PA) == 35 and all(v is not None for v in PA.values()))
check("every cluster variable has nonnegative coefficients (positivity)", all(c > 0 for p in PA.values() for c in p.values()))
check("control (CHS24, Theorem 4.2): every cluster variable is log-concave in this seed",
      all(not log_concave_violations(p) for p in PA.values()))
check("29 and 37 do not cross, so p29 p37^14 is a cluster monomial", not crosses((2, 9), (3, 7)))
f37, f29 = PA[(3, 7)], PA[(2, 9)]
check("p37 has 12 Laurent terms and p29 has 14", len(f37) == 12 and len(f29) == 14)
M = {ZERO: 1}
for _ in range(14):
    M = mul(M, f37)
M = mul(M, f29)
targets = [(-6, 7, -8, -14, 13, 0, q) for q in (-9, -8, -7)]
sliceA = [M.get(t, 0) for t in targets]
viol = log_concave_violations(M)
print("   M has %d terms; slice %s; %d violations" % (len(M), sliceA, len(viol)))
check("route A: the slice is 189189 z^-9 + 93522 z^-8 + 48048 z^-7", sliceA == [189189, 93522, 48048])
check("route A: 93522^2 - 189189*48048 = -343788588 < 0", 93522 ** 2 - 189189 * 48048 == -343788588)
check("route A: M has 342804 terms and 127 log-concavity violations", len(M) == 342804 and len(viol) == 127)
s = [M.get((-6, 7, -8, -14, 13, 0, q), 0) for q in range(-20, 10)]
nz = [i for i, v in enumerate(s) if v]
seg = s[nz[0]:nz[-1] + 1]
peak = seg.index(max(seg))
check("the exhibited slice is unimodal (unimodality is not refuted by it)",
      all(seg[i] <= seg[i + 1] for i in range(peak)) and all(seg[i] >= seg[i + 1] for i in range(peak, len(seg) - 1)))

# ---------------------------------------------------------------------------------------------------------------
# Route B: seed mutation with the exchange matrix, no polygon
# ---------------------------------------------------------------------------------------------------------------
print("Route B: seed mutation")
B0 = [[0, 0, -1, 0, 0, 0, -1], [0, 0, -1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 1, 0],
      [0, 0, 0, 1, 0, -1, 1], [0, 0, 0, -1, 1, 0, 0], [1, 0, 0, 0, -1, 0, 0]]


def mutB(B, k):
    return [[-B[i][j] if k in (i, j) else B[i][j] + (abs(B[i][k]) * B[k][j] + B[i][k] * abs(B[k][j])) // 2
             for j in range(n)] for i in range(n)]


def mono(xs, e):
    r = {ZERO: 1}
    for i, k in enumerate(e):
        for _ in range(k):
            r = mul(r, xs[i])
    return r


def mutX(xs, B, k):
    m = add(mono(xs, [max(B[j][k], 0) for j in range(n)]), mono(xs, [max(-B[j][k], 0) for j in range(n)]))
    q = exact_div(m, xs[k])
    ys = list(xs)
    ys[k] = q
    return ys, m


check("B0 is skew-symmetric", all(B0[i][j] == -B0[j][i] for i in range(n) for j in range(n)))
xs = [var(i) for i in range(n)]
B = B0
exact = True
for k in [2, 0, 1, 6, 4, 2, 3, 5]:
    xsprev = xs
    xs, m = mutX(xs, B, k)
    exact &= xs[k] is not None and mul(xs[k], xsprev[k]) == m
    B = mutB(B, k)
check("route B: every mutation step divides exactly, and new * old = the exchange binomial", exact and all(x is not None for x in xs))
check("route B: after mutating at 2, 0, 1, 6, 4, 2, 3, 5 the cluster has x3 = p37 and x5 = p29 (as in route A)",
      xs[3] == f37 and xs[5] == f29)


def is_path(B):
    if any(abs(v) > 1 for r in B for v in r):
        return False
    adj = [[j for j in range(n) if B[i][j]] for i in range(n)]
    deg = sorted(len(a) for a in adj)
    if deg != [1, 1] + [2] * (n - 2):
        return False
    seen, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n


check("type A7: mutating B0 at 3 gives the exchange matrix of a path", is_path(mutB(B0, 3)))

# the three slice coefficients by multinomial enumeration, without forming the product
terms = sorted(f37.items())


def coeff_pow(gamma, k):
    """Coefficient of x^gamma in p37^k = sum over multiplicities n_t (sum k, sum n_t e_t = gamma) of k!/prod n_t!."""
    total = 0
    m = len(terms)
    # remaining-range bounds per coordinate for pruning
    lo = [[min(terms[t][0][i] for t in range(s, m)) for i in range(n)] for s in range(m)]
    hi = [[max(terms[t][0][i] for t in range(s, m)) for i in range(n)] for s in range(m)]

    def rec(s, left, rem, denom):
        nonlocal total
        if s == m - 1:
            e = terms[s][0]
            if all(rem[i] == left * e[i] for i in range(n)):
                total += factorial(k) // (denom * factorial(left))
            return
        for c in range(left + 1):
            e = terms[s][0]
            r2 = [rem[i] - c * e[i] for i in range(n)]
            L = left - c
            if all(L * lo[s + 1][i] <= r2[i] <= L * hi[s + 1][i] for i in range(n)):
                rec(s + 1, L, r2, denom * factorial(c))
    rec(0, k, list(gamma), 1)
    return total


sliceB = [sum(c * coeff_pow(tuple(t[i] - b[i] for i in range(n)), 14) for b, c in f29.items()) for t in targets]
print("   slice by multinomial enumeration: %s" % sliceB)
check("route B: the slice is 189189, 93522, 48048 by multinomial enumeration", sliceB == [189189, 93522, 48048])

# ---------------------------------------------------------------------------------------------------------------
# Controls and planted defects
# ---------------------------------------------------------------------------------------------------------------
print("Controls")
Tfan = [(0, j) for j in range(2, 9)]
PF = ptolemy_polys(Tfan)
MF = {ZERO: 1}
for _ in range(14):
    MF = mul(MF, PF[(3, 7)])
MF = mul(MF, PF[(2, 9)])
vf = log_concave_violations(MF)
print("   in the fan seed at 0: M has %d terms, %d violations" % (len(MF), len(vf)))
check("control (Chen, arXiv:2610.09312v3, Theorem 1.3): M is log-concave in the fan seed at vertex 0", not vf)
bad = dict(f37)
k0 = sorted(bad)[0]
bad[k0] += 1
xs2 = [var(i) for i in range(n)]
B = B0
for k in [2, 0, 1, 6, 4, 2]:
    xs2, _ = mutX(xs2, B, k)
    B = mutB(B, k)
_, mrel = mutX(xs2, B, 3)
check("planted: a perturbed p37 fails its exchange relation p37 * x3 = (binomial)", mul(bad, xs2[3]) != mrel)
longest = max(len([1 for q in range(-30, 30) if (a[:j] + (q,) + a[j + 1:]) in MF]) for a in MF for j in range(n))
check("in the fan seed every coordinate slice of M has at most 2 nonzero terms (so log-concavity there is automatic)",
      longest == 2)
planted = next(((a, j) for a in sorted(M) for j in range(n)
                if a[:j] + (a[j] - 1,) + a[j + 1:] in M and a[:j] + (a[j] + 1,) + a[j + 1:] in M), None)
M_bad = dict(M)
del M_bad[planted[0]]
check("planted: deleting one interior coefficient of M adds a violation the checker reports",
      len(log_concave_violations(M_bad)) > len(viol))
check("planted: with the middle value raised to 95343 (> sqrt(189189*48048) = 95342.3...) the slice would be log-concave",
      95343 ** 2 >= 189189 * 48048 > 95342 ** 2 and 93522 ** 2 < 189189 * 48048)


# ---------------------------------------------------------------------------------------------------------------
# Witness 2: M2 = p36 * p18^19, not log-concave and not unimodal; seed dependence
# ---------------------------------------------------------------------------------------------------------------
print("Witness 2: p36 * p18^19 in the seed (a, b, c, z, d, e, f) = (p02, p24, p04, p05, p57, p79, p59)")


def mode_exists(seq):
    """Definition 3.7 for one slice (finite list, zeros outside): some q0 with nondecreasing before, nonincreasing from."""
    s = [0] + list(seq) + [0]
    return any(all(s[q] <= s[q + 1] for q in range(q0)) and all(s[q] >= s[q + 1] for q in range(q0, len(s) - 1))
               for q0 in range(len(s)))


check("planted: the unimodality test rejects (2, 1, 2) and (1, 0, 1) and accepts (1, 3, 3, 2) and (5)",
      not mode_exists([2, 1, 2]) and not mode_exists([1, 0, 1]) and mode_exists([1, 3, 3, 2]) and mode_exists([5]))
T2 = [(0, 2), (2, 4), (0, 4), (0, 5), (5, 7), (7, 9), (5, 9)]
P2 = ptolemy_polys(T2)
check("witness 2: all 35 diagonals reached from the seed with exact Ptolemy divisions",
      len(P2) == 35 and all(v is not None for v in P2.values()))
check("witness 2: the seed's diagonals do not cross, and 18 and 36 do not cross",
      not any(crosses(d, e) for d in T2 for e in T2) and not crosses((1, 8), (3, 6)))
f18, f36 = P2[(1, 8)], P2[(3, 6)]
M2 = {ZERO: 1}
for _ in range(19):
    M2 = mul(M2, f18)
M2 = mul(M2, f36)
slice2 = [M2.get((-11, 8, -9, q, 4, -19, 3), 0) for q in range(-10, -5)]
C = 5370856920
print("   M2 has %d terms; slice at z^-10..z^-6: %s" % (len(M2), slice2))
check("witness 2: M2 has 1050198 terms", len(M2) == 1050198)
check("witness 2: the slice is 0, 27C, 26C, 27C, 0 with C = 5370856920",
      slice2 == [0, 27 * C, 26 * C, 27 * C, 0])
check("witness 2: the slice is neither log-concave ((26C)^2 < (27C)^2) nor unimodal (no mode)",
      slice2[2] ** 2 < slice2[1] * slice2[3] and not mode_exists(slice2[1:4]))
nonuni = []
for j in range(n):
    slices = {}
    for a, c in M2.items():
        key = a[:j] + a[j + 1:]
        slices.setdefault(key, {})[a[j]] = c
    for key, d in slices.items():
        lo_, hi_ = min(d), max(d)
        if not mode_exists([d.get(q, 0) for q in range(lo_, hi_ + 1)]):
            nonuni.append((j, key))
print("   non-unimodal slices: %d, directions %s" % (len(nonuni), sorted({j for j, _ in nonuni})))
check("witness 2: exactly 3 coordinate slices of M2 are not unimodal, all in direction z",
      len(nonuni) == 3 and {j for j, _ in nonuni} == {3})


def quiver(Tl):
    idx = {d: i for i, d in enumerate(Tl)}
    Bq = [[0] * n for _ in range(n)]
    E = set(Tl) | sides()
    for u in range(N):
        for v in range(u + 1, N):
            for w in range(v + 1, N):
                tri = [(u, v), (v, w), (u, w)]
                if all(t in E for t in tri) and not any(crosses(t, e) for t in tri for e in Tl):
                    for s1, s2 in [(tri[0], tri[1]), (tri[1], tri[2]), (tri[2], tri[0])]:
                        if s1 in idx and s2 in idx:
                            Bq[idx[s1]][idx[s2]] += 1
                            Bq[idx[s2]][idx[s1]] -= 1
    return Bq


lU = [0, 1, 2, 0, 5, 4, 6, 3, 5, 2]
Bf = quiver(T2)
xs, Bm = [var(i) for i in range(n)], Bf
for k in lU:
    xs, _ = mutX(xs, Bm, k)
    Bm = mutB(Bm, k)
Tcomp = [(3, 5), (1, 3), (3, 6), (1, 8), (6, 8), (1, 6), (0, 8)]
check("route B: mutating the failing seed at 0, 1, 2, 0, 5, 4, 6, 3, 5, 2 gives the comparison seed "
      "(35, 13, 36, 18, 68, 16, 08), with x2 = p36 and x3 = p18 as in route A",
      all(xs[i] == P2[d] for i, d in enumerate(Tcomp)) and Bm == quiver(Tcomp))
PC = ptolemy_polys(Tcomp)
xs2, Bm2 = [var(i) for i in range(n)], quiver(Tcomp)
for k in reversed(lU):
    xs2, _ = mutX(xs2, Bm2, k)
    Bm2 = mutB(Bm2, k)
check("seed dependence: from the comparison seed the reversed sequence reaches the failing seed of the same "
      "algebra (same matrix, cluster = the failing diagonals)",
      Bm2 == Bf and all(xs2[i] == PC[d] for i, d in enumerate(T2)))
mono2 = mul(mul(PC[(3, 6)], PC[(1, 8)]), {ZERO: 1})
for _ in range(18):
    mono2 = mul(mono2, PC[(1, 8)])
check("seed dependence: in the comparison seed M2 is the single monomial x2 x3^19 (log-concave and unimodal)",
      mono2 == {(0, 0, 1, 19, 0, 0, 0): 1})
terms = sorted(f18.items())
slice2B = [sum(c * coeff_pow(tuple(t[i] - b[i] for i in range(n)), 19) for b, c in f36.items())
           for t in [(-11, 8, -9, q, 4, -19, 3) for q in (-9, -8, -7)]]
check("route B: the three slice coefficients by multinomial enumeration over the terms of p18",
      slice2B == [27 * C, 26 * C, 27 * C])

print("%d of %d checks passed" % (sum(results), len(results)))
sys.exit(0 if all(results) else 1)
