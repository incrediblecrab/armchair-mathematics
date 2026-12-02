#!/usr/bin/env python3
"""Gate for results/hall-littlewood-schur-positivity.

Setting (MathOverflow question 190646, I. Makhlin, December 2014): for a sequence of nonnegative integers
lambda = (lambda_1, ..., lambda_n) with lambda_i >= lambda_{i+1} + 2,
    P_lambda(x_1, ..., x_n; t) = sum_{sigma in S_n} sigma( x^lambda prod_{i<j} (x_i - t x_j) / (x_i - x_j) ).
R. Stanley (comment of December 21, 2014): under this condition the expansion of P_lambda(x; -t) in Schur functions
has coefficients that are polynomials in t with nonnegative coefficients.

Claim: n = 6, lambda = (10, 8, 6, 4, 2, 0). The coefficient of s_(6,6,6,4,4,4) in P_lambda(x_1, ..., x_6; -t) is
t^8 + 2 t^9 + 3 t^10 - t^11.

Route A (antisymmetrisation). Delta * P_lambda(x; -t) = Alt(x^lambda prod_{i<j} (x_i + t x_j)) with
Delta = prod_{i<j} (x_i - x_j), and Delta * s_mu = Alt(x^(mu + delta)), delta = (5, 4, 3, 2, 1, 0). So the s_mu
coefficient is the coefficient of x^(mu + delta) in Alt(...). The product is expanded exactly and every term is sorted
with its sign; all Schur coefficients are read off.
Route A'. The t^11 coefficient alone, as the run stated it: a sum over the 1365 four-element sets of pairs that supply
x_i instead of t x_j, each counted with the sign of the permutation sorting its exponent to (11, 10, 9, 6, 5, 4).
Route B (no antisymmetrisation). The defining sum over all 720 permutations of the rational function is evaluated at
exact rational points (x, t) and compared with sum_mu c_mu(-t) s_mu(x), each s_mu a ratio of two determinants.
Planted defects: changing the -1 at t^11 to +1 must break route B at every point; a lambda with a gap of 1 must fail
the admissibility check. Route A' is also compared with route A at t^11 for every Schur term.
If the Lean file is present, the numbers it states are compared with these. Standard library only.
Exit 0 only if every check passes.
"""

import random
import sys
import time
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

T0 = time.time()
results = []


def check(name, cond):
    results.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


N = 6
LAM = (10, 8, 6, 4, 2, 0)
MU = (6, 6, 6, 4, 4, 4)
DELTA = tuple(N - 1 - i for i in range(N))
TARGET = tuple(m + d for m, d in zip(MU, DELTA))
PAIRS = [(i, j) for i in range(N) for j in range(i + 1, N)]
CLAIMED = [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, -1]          # coefficient of t^k, k = 0..11


def admissible(lam):
    return all(x >= 0 for x in lam) and all(lam[i] >= lam[i + 1] + 2 for i in range(len(lam) - 1))


def inversions(v):
    return sum(1 for i in range(len(v)) for j in range(i + 1, len(v)) if v[i] < v[j])


def sort_sign(v):
    """(sorted decreasing, sign of the sorting permutation), or (None, 0) if v has a repeated entry."""
    if len(set(v)) < len(v):
        return None, 0
    return tuple(sorted(v, reverse=True)), (-1) ** inversions(v)


# ---------------------------------------------------------------------------------------------------------------
print("The statement's hypotheses")
check("lambda = (10,8,6,4,2,0) is admissible: nonnegative entries, every gap at least 2", admissible(LAM))
check("planted: (10,8,6,4,3,0) is not admissible", not admissible((10, 8, 6, 4, 3, 0)))
check("mu = (6,6,6,4,4,4) is a partition with exactly 6 parts (so s_mu is nonzero in 6 variables)",
      all(MU[i] >= MU[i + 1] for i in range(N - 1)) and MU[-1] > 0)
check("mu + delta = (11,10,9,6,5,4), strictly decreasing", TARGET == (11, 10, 9, 6, 5, 4))

# ---------------------------------------------------------------------------------------------------------------
print("Route A: expand x^lambda prod_{i<j} (x_i + t x_j) and antisymmetrise")
g = {(LAM, 0): 1}                     # (exponent vector, t-degree) -> integer coefficient
for (i, j) in PAIRS:
    new = {}
    for (e, k), c in g.items():
        ei = list(e); ei[i] += 1
        ej = list(e); ej[j] += 1
        for key in ((tuple(ei), k), (tuple(ej), k + 1)):
            new[key] = new.get(key, 0) + c
    g = {key: c for key, c in new.items() if c}
alt = {}                               # strictly decreasing exponent -> list of t-coefficients
for (e, k), c in g.items():
    s, sg = sort_sign(e)
    if s is None:
        continue
    poly = alt.setdefault(s, [0] * 16)
    poly[k] += sg * c
schur = {}
for s, poly in alt.items():
    mu = tuple(s[i] - DELTA[i] for i in range(N))
    while poly and poly[-1] == 0:
        poly = poly[:-1]
    if poly:
        schur[mu] = poly
negative = sorted(mu for mu, p in schur.items() if any(c < 0 for c in p))
print("   %d terms in the expansion; %d Schur terms; negative: %s" % (len(g), len(schur), negative))
check("route A: every index is a partition with at most 6 parts", all(
    all(mu[i] >= mu[i + 1] for i in range(N - 1)) and mu[-1] >= 0 for mu in schur))
check("route A: the coefficient of s_lambda is 1", schur.get(LAM) == [1])
check("route A: the coefficient of s_(6,6,6,4,4,4) is t^8 + 2t^9 + 3t^10 - t^11", schur.get(MU) == CLAIMED)
check("route A: s_(6,6,6,4,4,4) is the only Schur term with a negative coefficient (247 terms)",
      negative == [MU] and len(schur) == 247)

# ---------------------------------------------------------------------------------------------------------------
print("Route A': the t^11 coefficient as a signed count over four-element sets of pairs")


def signed_count(target):
    base = tuple(LAM[i] + i for i in range(N))               # every pair supplies t x_j: lambda + (0,1,2,3,4,5)
    even = odd = 0
    for S in combinations(PAIRS, 4):                         # the four pairs that supply x_i instead
        b = list(base)
        for (i, j) in S:
            b[i] += 1
            b[j] -= 1
        s, sg = sort_sign(tuple(b))
        if s == target:
            if sg == 1:
                even += 1
            else:
                odd += 1
    return even, odd


ev, od = signed_count(TARGET)
print("   even %d, odd %d, of %d sets" % (ev, od, len(list(combinations(PAIRS, 4)))))
check("route A': 26 sets sort to (11,10,9,6,5,4) by an even permutation and 27 by an odd one: 26 - 27 = -1",
      (ev, od) == (26, 27))
t11 = {mu: (p[11] if len(p) > 11 else 0) for mu, p in schur.items()}
cross = all(t11[mu] == (lambda e: e[0] - e[1])(signed_count(tuple(mu[i] + DELTA[i] for i in range(N))))
            for mu in schur)
check("route A' agrees with route A on the t^11 coefficient of every one of the 247 Schur terms", cross)

# ---------------------------------------------------------------------------------------------------------------
print("Route B: the defining sum at exact rational points")


def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                for k in range(c, n):
                    M[r][k] -= f * M[c][k]
    return d


PERMS = list(permutations(range(N)))


def P_direct(x, t):
    """sum over sigma of sigma( x^lambda prod_{i<j} (x_i - t x_j)/(x_i - x_j) ), at the parameter value t."""
    total = Fraction(0)
    for s in PERMS:
        y = [x[s[i]] for i in range(N)]                      # sigma acts by x_i -> x_{sigma(i)}
        term = Fraction(1)
        for i in range(N):
            term *= y[i] ** LAM[i]
        for (i, j) in PAIRS:
            term *= (y[i] - t * y[j]) / (y[i] - y[j])
        total += term
    return total


def schur_eval(mu, x):
    num = det([[x[i] ** (mu[j] + DELTA[j]) for j in range(N)] for i in range(N)])
    den = det([[x[i] ** DELTA[j] for j in range(N)] for i in range(N)])
    return num / den


def expansion_eval(coeffs, x, t):
    """sum_mu c_mu(t) s_mu(x), where coeffs are the coefficients of P_lambda(x; -t), evaluated at parameter t."""
    total = Fraction(0)
    for mu, p in coeffs.items():
        total += sum(c * t ** k for k, c in enumerate(p)) * schur_eval(mu, x)
    return total


random.seed(190646)
points = []
for _ in range(3):
    x = [Fraction(random.randint(1, 40), random.randint(1, 9)) for _ in range(N)]
    while len(set(x)) < N:
        x = [Fraction(random.randint(1, 40), random.randint(1, 9)) for _ in range(N)]
    t = Fraction(random.randint(1, 30), random.randint(1, 7))
    points.append((x, t))
agree = []
for x, t in points:
    lhs = P_direct(x, -t)                                    # P_lambda(x; -t)
    agree.append(lhs == expansion_eval(schur, x, t))
check("route B: at three random rational points, the defining sum P_lambda(x; -t) equals sum_mu c_mu(t) s_mu(x)",
      all(agree))
planted = dict(schur)
planted[MU] = CLAIMED[:11] + [1]
broken = [P_direct(x, -t) != expansion_eval(planted, x, t) for x, t in points]
check("planted: with +t^11 in place of -t^11 on s_(6,6,6,4,4,4), every point disagrees", all(broken))

# ---------------------------------------------------------------------------------------------------------------
lean = Path(__file__).resolve().parent.parent / "lean" / "HallLittlewoodSchur" / "Coefficient.lean"
if lean.exists():
    print("The Lean statement's data")
    txt = lean.read_text()
    check("Lean file states lambda = ![10, 8, 6, 4, 2, 0] and mu = ![6, 6, 6, 4, 4, 4]",
          "![10, 8, 6, 4, 2, 0]" in txt and "![6, 6, 6, 4, 4, 4]" in txt)
    check("Lean file states the t^11 coefficient -1", "= -1" in txt)

print("%d of %d checks passed" % (sum(results), len(results)))
sys.exit(0 if all(results) else 1)
