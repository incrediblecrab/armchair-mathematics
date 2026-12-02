#!/usr/bin/env python3
"""Gate for results/latin-tableaux-monotonicity (S. Daugherty, M. Fahnestock, S. Huxtable, M. Larson, N. Al Munayes,
S. Peacock, arXiv:2610.29291v1, Conjecture 6.1).

Conjecture 6.1: if lambda and mu are wide partitions where lambda_i = mu_i + 1 for some i in [l(lambda) - 1] and
lambda_j = mu_j when j != i, then LT(lambda) >= LT(mu). A Latin tableau of shape lambda (and type lambda') fills the
diagram so that row i contains exactly the entries 1..lambda_i and no entry repeats within a column; LT counts them.
lambda is wide if mu dominates mu' for every subpartition mu (a selection of rows) of lambda.

Witness: lambda = (6,6,4,3,3,1), mu = (6,6,4,3,2,1), i = 5: LT(lambda) = 64 < 88 = LT(mu).
Standard library only. Wideness is checked twice (row index subsets; sub-multisets of part sizes), LT is counted
twice (cell-by-cell backtracking with every filling validated; column-by-column dynamic programming). Anchors from the
paper: 12 Latin squares of size 3 (Example 1.1) and 576 tableaux of shape (6,5,4,3,3) (page 12). Exit 0 only if all pass.
"""
import sys
from itertools import combinations, product, permutations
from functools import lru_cache

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


LAM = (6, 6, 4, 3, 3, 1)
MU = (6, 6, 4, 3, 2, 1)


def conjugate(p):
    return tuple(sum(1 for r in p if r > j) for j in range(p[0])) if p else ()


def dominates(a, b):
    """a >= b in dominance order: every partial sum of a is at least that of b (shorter one padded by zeros)."""
    sa = sb = 0
    for i in range(max(len(a), len(b))):
        sa += a[i] if i < len(a) else 0
        sb += b[i] if i < len(b) else 0
        if sa < sb:
            return False
    return True


def wide_rows(lam):
    """Method A: every nonempty set of rows, as a partition, dominates its conjugate."""
    for r in range(1, len(lam) + 1):
        for idx in combinations(range(len(lam)), r):
            sub = tuple(sorted((lam[i] for i in idx), reverse=True))
            if not dominates(sub, conjugate(sub)):
                return False
    return True


def wide_multisets(lam):
    """Method B: every sub-multiset of the part sizes, with its own partial-sum and column-count code."""
    sizes = sorted(set(lam), reverse=True)
    mult = [lam.count(s) for s in sizes]
    for choice in product(*[range(m + 1) for m in mult]):
        parts = [s for s, c in zip(sizes, choice) for _ in range(c)]
        if not parts:
            continue
        cols = [len([x for x in parts if x >= j]) for j in range(1, parts[0] + 1)]
        run_p = run_c = 0
        for t in range(max(len(parts), len(cols))):
            run_p += parts[t] if t < len(parts) else 0
            run_c += cols[t] if t < len(cols) else 0
            if run_p < run_c:
                return False
    return True


def valid_tableau(lam, rows):
    if [len(r) for r in rows] != list(lam):
        return False
    if any(sorted(r) != list(range(1, len(r) + 1)) for r in rows):
        return False
    for j in range(lam[0]):
        col = [r[j] for r in rows if j < len(r)]
        if len(set(col)) != len(col):
            return False
    return True


def lt_backtrack(lam):
    """Method A: fill row by row, each row a permutation of 1..lambda_i avoiding the entries above it; validate every result."""
    found = []

    def rec(i, rows):
        if i == len(lam):
            found.append(tuple(tuple(r) for r in rows))
            return
        for perm in permutations(range(1, lam[i] + 1)):
            if all(perm[j] != r[j] for r in rows for j in range(lam[i]) if j < len(r)):
                rec(i + 1, rows + [perm])

    rec(0, [])
    good = all(valid_tableau(lam, t) for t in found) and len(set(found)) == len(found)
    return len(found), good


def lt_columns(lam):
    """Method B: fill column by column; state = for each row, the set (bitmask) of entries already used in it."""
    conj = conjugate(lam)

    @lru_cache(maxsize=None)
    def count(j, used):
        if j == len(conj):
            return 1 if all(used[i] == (1 << lam[i]) - 1 for i in range(len(lam))) else 0
        h = conj[j]

        def place(i, colmask, used_now):
            if i == h:
                return count(j + 1, used_now)
            s = 0
            for e in range(lam[i]):
                bit = 1 << e
                if not (used_now[i] & bit) and not (colmask & bit):
                    nu = used_now[:i] + (used_now[i] | bit,) + used_now[i + 1:]
                    s += place(i + 1, colmask | bit, nu)
            return s

        return place(0, 0, used)

    return count(0, tuple(0 for _ in lam))


def main():
    check("lambda = (6,6,4,3,3,1) and mu = (6,6,4,3,2,1) differ only in row i = 5, by one, and 5 is in [l(lambda) - 1] = [5]",
          [a - b for a, b in zip(LAM, MU)] == [0, 0, 0, 0, 1, 0] and len(LAM) == len(MU) == 6 and 1 <= 5 <= len(LAM) - 1)
    check("lambda is wide (method A: all 63 row subsets)", wide_rows(LAM))
    check("lambda is wide (method B: all sub-multisets of part sizes)", wide_multisets(LAM))
    check("mu is wide (method A)", wide_rows(MU))
    check("mu is wide (method B)", wide_multisets(MU))

    a_lam, good_lam = lt_backtrack(LAM)
    a_mu, good_mu = lt_backtrack(MU)
    b_lam, b_mu = lt_columns(LAM), lt_columns(MU)
    print("      LT(lambda): backtracking %d, columns %d;  LT(mu): backtracking %d, columns %d" % (a_lam, b_lam, a_mu, b_mu))
    check("LT(lambda) = 64 by both methods, every enumerated filling valid and distinct", a_lam == b_lam == 64 and good_lam)
    check("LT(mu) = 88 by both methods, every enumerated filling valid and distinct", a_mu == b_mu == 88 and good_mu)
    check("LT(lambda) = 64 < 88 = LT(mu), so the conclusion LT(lambda) >= LT(mu) fails", a_lam < a_mu)

    # ---- anchors from the paper
    check("anchor: 12 Latin squares of size 3 (Example 1.1), both methods", lt_backtrack((3, 3, 3))[0] == lt_columns((3, 3, 3)) == 12)
    check("anchor: 576 Latin tableaux of shape (6,5,4,3,3) (page 12), both methods", lt_backtrack((6, 5, 4, 3, 3))[0] == lt_columns((6, 5, 4, 3, 3)) == 576)
    check("anchor: (4,1,1) is not wide (page 3), both methods", not wide_rows((4, 1, 1)) and not wide_multisets((4, 1, 1)))
    check("anchor: the five wide partitions of 6 are (6), (5,1), (4,2), (3,3), (3,2,1) (Example 2.3), both methods",
          [p for p in [(6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1), (3, 1, 1, 1), (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)]
           if wide_rows(p) and wide_multisets(p)] == [(6,), (5, 1), (4, 2), (3, 3), (3, 2, 1)])

    # ---- planted defects
    t = [list(range(1, r + 1)) for r in LAM]
    check("plant: the validator rejects the filling with every row 1..lambda_i (columns repeat)", not valid_tableau(LAM, t))
    check("plant: the validator rejects a Latin square with two entries of one row swapped into a repeated column",
          not valid_tableau((3, 3, 3), [(1, 2, 3), (2, 3, 1), (2, 1, 3)]) and valid_tableau((3, 3, 3), [(1, 2, 3), (2, 3, 1), (3, 1, 2)]))
    check("plant: the dominance test rejects (1,1) against its conjugate (2)", not dominates((1, 1), (2,)) and dominates((2,), (1, 1)))

    print("%d of %d checks passed" % (sum(OK), len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
