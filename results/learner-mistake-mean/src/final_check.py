#!/usr/bin/env python3
"""Gate for results/learner-mistake-mean (M. Daga, S. P. Ramu, arXiv:2611.28727v1, Section 11.1, problem (4)).

Problem (4): for every m, find a learner for Int_m that makes at most Ldim(Int_m) mistakes against every adversary and,
on a uniformly random target presented in uniformly random order, no more mistakes on average than the natural learner.
Int_m = {empty} u {[a, b] : 1 <= a <= b <= m}. The natural learner (page 21, Remark 25) predicts 0 until the first
positive; after it, 1 between the smallest and largest positive seen, 0 where no remaining interval reaches, and on
either side 1 exactly when more than half of the remaining candidates for that endpoint put the point inside.

Claim: at m = 24 (Ldim 7) the natural learner averages 62525381384/20145286161 (about 3.10372) mistakes, and every
deterministic learner that never exceeds 7 mistakes averages at least 2506417370713/805811446440 (about 3.11043).
So no such learner exists at m = 24; the same holds at m = 25 and 26.

Methods:
  1. exact rational backward dynamic programming on abstract states (gap multiset before the first positive; numbers
     of uncertain points left and right after it), Littlestone dimension by the recursion of Fact 7;
  2. the same quantities as integer totals over (target, order) pairs, with a separately written state recursion and
     the Littlestone dimension of the post-positive states from Lemmas 8, 9, 12 (lambda(kL+1) + lambda(kR+1));
  3. for m <= 7, literal brute force with explicit targets, explicit version spaces and all orders.
The constrained minimum: a learner meets the worst-case bound iff after every history the Littlestone dimension of
the consistent targets is at most the remaining budget; every history has positive probability on random streams.
Standard library only. Exit 0 only if every check passes.
"""
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import factorial, sqrt

sys.setrecursionlimit(100000)
T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


def lam(x):
    return x.bit_length() - 1      # floor(lg x), x >= 1


def P(d):
    """Theorem 1's sequence (page 3)."""
    if d <= 2:
        return d + 1
    t, r = divmod(d, 2)
    return 5 * 2 ** (t - 1) if r else 7 * 2 ** (t - 2)


def norm(g):
    return tuple(sorted(x for x in g if x > 0))


# ===============================================================================================================
# Method 1: rationals, backward
# ===============================================================================================================
def post_moves(kL, kR):
    """Uncertain point x: (probability-weight numerator of 'inside', number of candidates, natural prediction,
    child if inside, child if outside). Side with k uncertain points has k+1 endpoint candidates; the i-th point from
    the outer end is inside for i of them."""
    out = []
    for side, k in ((0, kL), (1, kR)):
        for i in range(1, k + 1):
            pos = (i - 1, kR) if side == 0 else (kL, i - 1)
            neg = (k - i, kR) if side == 0 else (kL, k - i)
            out.append((i, k + 1, 1 if 2 * i > k + 1 else 0, pos, neg))
    return out


@lru_cache(maxsize=None)
def L1_post(kL, kR):
    best = 0
    for _, _, _, pos, neg in post_moves(kL, kR):
        best = max(best, 1 + min(L1_post(*pos), L1_post(*neg)))
    return best


def pre_moves(g):
    """Gap multiset g (all queried points negative). Point i of a gap of length L: inside for i*(L-i+1) intervals."""
    out = []
    for idx, L in enumerate(g):
        rest = g[:idx] + g[idx + 1:]
        for i in range(1, L + 1):
            out.append((i * (L - i + 1), (i - 1, L - i), norm(rest + (i - 1, L - i))))
    return out


def V_pre(g):
    return 1 + sum(L * (L + 1) // 2 for L in g)


@lru_cache(maxsize=None)
def L1_pre(g):
    best = 0
    for _, pos, neg in pre_moves(g):
        best = max(best, 1 + min(L1_post(*pos), L1_pre(neg)))
    return best


@lru_cache(maxsize=None)
def E1_nat_post(kL, kR):
    k = kL + kR
    if k == 0:
        return F(0)
    tot = F(0)
    for w, c, pred, pos, neg in post_moves(kL, kR):
        p = F(w, c)
        tot += p * ((pred != 1) + E1_nat_post(*pos)) + (1 - p) * ((pred != 0) + E1_nat_post(*neg))
    return tot / k


@lru_cache(maxsize=None)
def E1_nat_pre(g):
    k = sum(g)
    if k == 0:
        return F(0)
    V = V_pre(g)
    tot = F(0)
    for w, pos, neg in pre_moves(g):
        p = F(w, V)
        tot += p * (1 + E1_nat_post(*pos)) + (1 - p) * E1_nat_pre(neg)
    return tot / k


@lru_cache(maxsize=None)
def E1_opt_post(kL, kR, b):
    if b < 0 or L1_post(kL, kR) > b:
        return None
    k = kL + kR
    if k == 0:
        return F(0)
    tot = F(0)
    for w, c, _, pos, neg in post_moves(kL, kR):
        p = F(w, c)
        best = None
        for pred in (0, 1):
            ep = E1_opt_post(*pos, b - (pred != 1))
            en = E1_opt_post(*neg, b - (pred != 0))
            if ep is None or en is None:
                continue
            v = p * ((pred != 1) + ep) + (1 - p) * ((pred != 0) + en)
            best = v if best is None or v < best else best
        tot += best
    return tot / k


@lru_cache(maxsize=None)
def E1_opt_pre(g, b):
    if b < 0 or L1_pre(g) > b:
        return None
    k = sum(g)
    if k == 0:
        return F(0)
    V = V_pre(g)
    tot = F(0)
    for w, pos, neg in pre_moves(g):
        p = F(w, V)
        best = None
        for pred in (0, 1):
            ep = E1_opt_post(*pos, b - (pred != 1))
            en = E1_opt_pre(neg, b - (pred != 0))
            if ep is None or en is None:
                continue
            v = p * ((pred != 1) + ep) + (1 - p) * ((pred != 0) + en)
            best = v if best is None or v < best else best
        tot += best
    return tot / k


@lru_cache(maxsize=None)
def W_nat_post(kL, kR):
    """Worst case of the natural learner (adversary picks point and label)."""
    best = 0
    for _, _, pred, pos, neg in post_moves(kL, kR):
        best = max(best, (pred != 1) + W_nat_post(*pos), (pred != 0) + W_nat_post(*neg))
    return best


@lru_cache(maxsize=None)
def W_nat_pre(g):
    best = 0
    for _, pos, neg in pre_moves(g):
        best = max(best, 1 + W_nat_post(*pos), W_nat_pre(neg))
    return best


# ===============================================================================================================
# Method 2: integer totals over (target, order) pairs
# ===============================================================================================================
def L2_post(kL, kR):
    """Lemmas 8, 9, 12: after a positive, the class is a product of two threshold classes with kL+1 and kR+1 members."""
    return lam(kL + 1) + lam(kR + 1)


@lru_cache(maxsize=None)
def L2_pre(gaps):
    if not gaps:
        return 0
    best = 0
    for j, L in enumerate(gaps):
        if j and gaps[j - 1] == L:
            continue
        others = list(gaps[:j] + gaps[j + 1:])
        for i in range(1, L + 1):
            neg = tuple(sorted([x for x in others + [i - 1, L - i] if x]))
            best = max(best, 1 + min(L2_post(i - 1, L - i), L2_pre(neg)))
    return best


def uncertain_post(s):
    return s[0] + s[1]


@lru_cache(maxsize=None)
def S2_post(kL, kR, b):
    """(total mistakes summed over targets and orders of the kL+kR uncertain points, or None if infeasible).
    b = None means the natural learner (no budget); otherwise the constrained optimum with budget b."""
    if b is not None and (b < 0 or L2_post(kL, kR) > b):
        return None
    k = kL + kR
    if k == 0:
        return 0
    total = 0
    for side, kk in ((0, kL), (1, kR)):
        for i in range(1, kk + 1):
            n_in = i * ((kR + 1) if side == 0 else (kL + 1))          # targets with x inside
            n_out = (kk + 1 - i) * ((kR + 1) if side == 0 else (kL + 1))
            ch_in = (i - 1, kR) if side == 0 else (kL, i - 1)
            ch_out = (kk - i, kR) if side == 0 else (kL, kk - i)
            f_in = factorial(k - 1) // factorial(uncertain_post(ch_in))
            f_out = factorial(k - 1) // factorial(uncertain_post(ch_out))
            options = [1 if 2 * i > kk + 1 else 0] if b is None else [0, 1]
            best = None
            for pred in options:
                si = S2_post(*ch_in, None if b is None else b - (pred != 1))
                so = S2_post(*ch_out, None if b is None else b - (pred != 0))
                if si is None or so is None:
                    continue
                v = (n_in * factorial(k - 1) * (pred != 1) + f_in * si
                     + n_out * factorial(k - 1) * (pred != 0) + f_out * so)
                best = v if best is None or v < best else best
            total += best
    return total


@lru_cache(maxsize=None)
def S2_pre(gaps, b):
    if b is not None and (b < 0 or L2_pre(gaps) > b):
        return None
    k = sum(gaps)
    if k == 0:
        return 0
    total = 0
    for j, L in enumerate(gaps):
        others = list(gaps[:j] + gaps[j + 1:])
        for i in range(1, L + 1):
            n_in = i * (L - i + 1)
            n_out = V_pre(gaps) - n_in
            neg = tuple(sorted([x for x in others + [i - 1, L - i] if x]))
            f_in = factorial(k - 1) // factorial(L - 1)              # after a positive: i-1 + L-i uncertain points
            f_out = factorial(k - 1) // factorial(sum(neg))
            options = [0] if b is None else [0, 1]
            best = None
            for pred in options:
                si = S2_post(i - 1, L - i, None if b is None else b - (pred != 1))
                so = S2_pre(neg, None if b is None else b - (pred != 0))
                if si is None or so is None:
                    continue
                v = (n_in * factorial(k - 1) * (pred != 1) + f_in * si
                     + n_out * factorial(k - 1) * (pred != 0) + f_out * so)
                best = v if best is None or v < best else best
            total += best
    return total


def E2(m, b):
    s = S2_pre(norm((m,)), b)
    return None if s is None else F(s, V_pre(norm((m,))) * factorial(m))


# ===============================================================================================================
# Method 3: literal brute force for small m
# ===============================================================================================================
def targets(m):
    return [None] + [(a, b) for a in range(1, m + 1) for b in range(a, m + 1)]


def label(t, x):
    return 1 if t is not None and t[0] <= x <= t[1] else 0


def natural_predict(VS, seen_pos, x):
    labels = {label(t, x) for t in VS}
    if len(labels) == 1:
        return labels.pop()
    if not seen_pos:
        return 0
    lo, hi = min(seen_pos), max(seen_pos)
    if lo <= x <= hi:
        return 1
    if x < lo:
        cand = {t[0] for t in VS}
        return 1 if 2 * sum(1 for a in cand if a <= x) > len(cand) else 0
    cand = {t[1] for t in VS}
    return 1 if 2 * sum(1 for bb in cand if bb >= x) > len(cand) else 0


def brute_natural(m):
    T = targets(m)
    total = 0
    worst = 0
    for t in T:
        for order in permutations(range(1, m + 1)):
            VS = list(T)
            seen = []
            mist = 0
            for x in order:
                y = label(t, x)
                mist += natural_predict(VS, seen, x) != y
                VS = [u for u in VS if label(u, x) == y]
                if y:
                    seen.append(x)
            total += mist
            worst = max(worst, mist)
    return F(total, len(T) * factorial(m))


def brute_ldim(VS, pts):
    @lru_cache(maxsize=None)
    def L(vs, rem):
        best = 0
        for x in rem:
            v1 = frozenset(t for t in vs if label(t, x))
            v0 = vs - v1
            if v0 and v1:
                r = tuple(p for p in rem if p != x)
                best = max(best, 1 + min(L(v0, r), L(v1, r)))
        return best
    return L(VS, pts)


def brute_opt(m, budget):
    """Explicit states (unqueried points, version space, budget); next point uniform among the unqueried; target
    uniform on the version space; the learner chooses the prediction, keeping Ldim(child) <= remaining budget."""
    @lru_cache(maxsize=None)
    def ld(vs, rem):
        return brute_ldim(vs, rem)

    @lru_cache(maxsize=None)
    def E(rem, vs, b):
        if b < 0 or ld(vs, rem) > b:
            return None
        if not rem:
            return F(0)
        tot = F(0)
        for x in rem:
            r = tuple(p for p in rem if p != x)
            v1 = frozenset(t for t in vs if label(t, x))
            v0 = vs - v1
            best = None
            for pred in (0, 1):
                val = F(0)
                feasible = True
                for y, vy in ((1, v1), (0, v0)):
                    if not vy:
                        continue
                    sub = E(r, vy, b - (pred != y))
                    if sub is None:
                        feasible = False
                        break
                    val += F(len(vy), len(vs)) * ((pred != y) + sub)
                if feasible and (best is None or val < best):
                    best = val
            if best is None:
                return None
            tot += best
        return tot / len(rem)
    return E(tuple(range(1, m + 1)), frozenset(targets(m)), budget)


# ===============================================================================================================
MMAX = 30
print("Littlestone dimension, worst case of the natural learner, and both means for m = 0..%d" % MMAX)
rows = {}
for m in range(MMAX + 1):
    g = norm((m,))
    d1, d2 = L1_pre(g), L2_pre(g)
    N = W_nat_pre(g)
    en1, eo1 = E1_nat_pre(g), E1_opt_pre(g, d1)
    rows[m] = (d1, d2, N, en1, eo1)
    print("   m=%2d  Ldim %d  N(m) %d  natural %.6f  constrained %.6f%s" % (
        m, d1, N, en1, eo1, "   <- no learner qualifies" if eo1 > en1 else ""), flush=True)

check("Ldim by Fact 7 (method 1) = Ldim with Lemma 12's product formula (method 2) = Theorem 1's max{d : P(d) <= m+1}, "
      "m <= %d" % MMAX, all(rows[m][0] == rows[m][1] == max(d for d in range(30) if P(d) <= m + 1)
                             for m in range(MMAX + 1)))
nat_formula = {m: 1 + max(lam(x) + lam(m - x + 1) for x in range(1, m + 1)) for m in range(1, MMAX + 1)}
check("worst case of the natural learner = 1 + max_x lambda(x) + lambda(m-x+1) (Remark 25's adversary), 1 <= m <= %d"
      % MMAX, all(rows[m][2] == nat_formula[m] for m in range(1, MMAX + 1)))
gap = [m for m in range(1, MMAX + 1) if rows[m][2] > rows[m][0]]
print("   m with N(m) = Ldim + 1:", gap)
check("N(m) = Ldim + 1 exactly at 3, 5, 7, 8, 11, 12, 15-18, 23-26 (Remark 25 lists 3, 5, 7, 8, 11, 12, 15, 16, ...)",
      gap == [3, 5, 7, 8, 11, 12, 15, 16, 17, 18, 23, 24, 25, 26] and all(rows[m][2] - rows[m][0] <= 1
                                                                              for m in range(1, MMAX + 1)))

print("Method 2 (integer totals) for every m <= %d" % MMAX)
ok2 = True
for m in range(MMAX + 1):
    d = rows[m][0]
    ok2 &= (E2(m, None) == rows[m][3] and E2(m, d) == rows[m][4])
check("method 2 reproduces the natural mean and the constrained minimum exactly for every m <= %d" % MMAX, ok2)

print("Method 3 (literal brute force) for m <= 7")
ok3 = True
for m in range(1, 8):
    bn = brute_natural(m)
    bo = brute_opt(m, rows[m][0])
    print("   m=%d  natural %s  constrained %s" % (m, bn, bo), flush=True)
    ok3 &= (bn == rows[m][3] and bo == rows[m][4])
check("brute force over all targets, all orders and explicit version spaces matches both means for m = 1..7 "
      "(includes m = 3, 5, 7 where the constraint binds)", ok3)

nat24 = F(62525381384, 20145286161)
opt24 = F(2506417370713, 805811446440)
check("m = 24: Ldim = 7 and N(24) = 8", rows[24][0] == 7 and rows[24][2] == 8)
check("m = 24: natural mean = 62525381384/20145286161 (methods 1 and 2)", rows[24][3] == nat24 == E2(24, None))
check("m = 24: minimum over learners with at most 7 mistakes = 2506417370713/805811446440 (methods 1 and 2)",
      rows[24][4] == opt24 == E2(24, 7))
check("m = 24: constrained minimum exceeds the natural mean by %s (about %.6f)" % (opt24 - nat24, float(opt24 - nat24)),
      opt24 > nat24)
check("m = 25 and 26: likewise no learner qualifies (%.5f > %.5f, %.5f > %.5f)"
      % (rows[25][4], rows[25][3], rows[26][4], rows[26][3]), rows[25][4] > rows[25][3] and rows[26][4] > rows[26][3])
others = [m for m in gap if m not in (24, 25, 26)]
check("at every other m <= %d with N(m) > Ldim some qualifying learner exists (exact comparison; m = 12 margin %s)"
      % (MMAX, rows[12][3] - rows[12][4]), all(rows[m][4] <= rows[m][3] for m in others))
check("consistency: where N(m) = Ldim the natural learner is feasible, and the constrained minimum is at most its mean",
      all(rows[m][4] <= rows[m][3] for m in range(MMAX + 1) if m not in gap))
dev = abs(float(rows[15][3]) - 2.67)
check("statistical anchor, Table 4: natural mean at m = 15 is %.4f against 2.67 (SD 1.04, 5000 trials); "
      "difference %.3f < 3 standard errors %.3f" % (rows[15][3], dev, 3 * 1.04 / sqrt(5000)), dev < 3 * 1.04 / sqrt(5000))

print("Planted defects")


@lru_cache(maxsize=None)
def E_bad_post(kL, kR):
    """Natural learner with the majority rule reversed (predict 1 iff at most half)."""
    k = kL + kR
    if k == 0:
        return F(0)
    tot = F(0)
    for w, c, pred, pos, neg in post_moves(kL, kR):
        p = F(w, c)
        pred = 1 - pred
        tot += p * ((pred != 1) + E_bad_post(*pos)) + (1 - p) * ((pred != 0) + E_bad_post(*neg))
    return tot / k


check("planted: reversing the natural learner's majority rule changes the m = 24 post-positive means",
      E_bad_post(10, 10) != E1_nat_post(10, 10))
check("planted: with budget 6 < Ldim at m = 24 no learner is feasible (both methods)",
      E1_opt_pre(norm((24,)), 6) is None and E2(24, 6) is None)
check("planted: with budget 8 the constrained minimum at m = 24 is at most the natural mean (the natural learner is "
      "allowed again)", E1_opt_pre(norm((24,)), 8) <= nat24)

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
