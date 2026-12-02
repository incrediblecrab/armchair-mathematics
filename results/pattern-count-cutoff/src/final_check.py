#!/usr/bin/env python3
"""Gate for results/pattern-count-cutoff (arXiv:2610.29846v1, Section 7, item 8).

Item 8 asks whether 5 is a cutoff for any pair of pattern-overlap combinations of arbitrary length: whether two
combinations whose enumerations agree for 1..5 occurrences must agree for all numbers of occurrences.
Definition 2.6: for a K-pattern pi, 1 <= m < K, d = K - m, a permutation sigma of length n = K + (j-1)d (m, j)-packs pi
if its windows starting at positions 1, 1+d, ..., 1+(j-1)d are order-isomorphic to pi. N(j) counts these sigma.

Witness (K = 13): pi1 = 5 1 10 6 2 11 7 3 12 8 4 13 9 with overlap 10 and pi2 = 1 5 10 13 2 6 9 12 3 7 8 11 4 with
overlap 9. Both give 1, 4, 25, 196, 1764 for j = 1..5, then 19188 against 17424 at j = 6.

N(j) is the number of linear extensions of the poset the windows impose on the positions; it is counted twice:
  method 1: every pair of positions inside each window, bottom-up dynamic programming over down-sets;
  method 2: only the relations between consecutive values inside each window (a generating set), top-down memoised
            recursion that removes a maximal element of the remaining down-set.
Both are checked against a literal brute force over permutations (Definition 2.6) on small cases, and against the
paper's page 48: the Catalan class 1324-2, 14253-3, 136245-3, 142536-4, 1376245-3, 369247815-5, 162738495-7 and the
pair 125634-2, 167359248-3, for 1..7 occurrences. Standard library only. Exit 0 only if every check passes.
"""
import sys
import time
from itertools import permutations
from functools import lru_cache
from math import comb

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


def parse(s):
    return tuple(int(c) for c in s)


# ---------------------------------------------------------------------------------------------------------------
def count_m1(pi, m, j):
    """Method 1: for every window and every pair (a, b) with pi[a] < pi[b], position s+a lies below s+b. Count linear
    extensions by layers: dictionary down-set mask -> number of ways to build it by adding minimal elements."""
    K = len(pi)
    d = K - m
    n = K + (j - 1) * d
    below = [0] * n
    for t in range(j):
        s = t * d
        for a in range(K):
            for b in range(K):
                if pi[a] < pi[b]:
                    below[s + b] |= 1 << (s + a)
    layer = {0: 1}
    for _ in range(n):
        nxt = {}
        for mask, c in layer.items():
            for x in range(n):
                if not mask >> x & 1 and (below[x] & mask) == below[x]:
                    nm = mask | 1 << x
                    nxt[nm] = nxt.get(nm, 0) + c
        layer = nxt
    return layer.get((1 << n) - 1, 0)


def count_m2(pi, m, j):
    """Method 2: only cover relations inside each window: the position holding value v lies below the position holding
    value v+1. Top-down recursion on the remaining set, which is always a down-set, so an element is maximal in it iff
    none of its generating successors remains."""
    K = len(pi)
    d = K - m
    n = K + (j - 1) * d
    where = {v: a for a, v in enumerate(pi)}
    succ = [0] * n
    for t in range(j):
        s = t * d
        for v in range(1, K):
            succ[s + where[v]] |= 1 << (s + where[v + 1])

    @lru_cache(maxsize=None)
    def f(rem):
        if rem == 0:
            return 1
        tot = 0
        r = rem
        while r:
            low = r & -r
            x = low.bit_length() - 1
            r ^= low
            if succ[x] & rem == 0:
                tot += f(rem ^ low)
        return tot
    res = f((1 << n) - 1)
    f.cache_clear()
    return res


def order_iso(w, pi):
    return all((w[a] < w[b]) == (pi[a] < pi[b]) for a in range(len(pi)) for b in range(a + 1, len(pi)))


def count_brute(pi, m, j):
    """Definition 2.6 read literally: permutations sigma of length K+(j-1)d whose windows at 1, 1+d, ... ~ pi."""
    K = len(pi)
    d = K - m
    n = K + (j - 1) * d
    return sum(all(order_iso(s[t * d:t * d + K], pi) for t in range(j)) for s in permutations(range(1, n + 1)))


# ---------------------------------------------------------------------------------------------------------------
print("Definition 2.6 read literally, against both counting methods")
small = [("1324", 1, 2), ("1324", 2, 2), ("1324", 2, 3), ("213", 1, 3), ("14253", 2, 2), ("1324", 1, 3),
         ("14253", 3, 3), ("2413", 2, 3), ("132", 1, 4)]
ok_small = True
for s, m, j in small:
    pi = parse(s)
    b, c1, c2 = count_brute(pi, m, j), count_m1(pi, m, j), count_m2(pi, m, j)
    print("   %s-%d, j=%d: brute %d, method 1 %d, method 2 %d" % (s, m, j, b, c1, c2))
    ok_small &= (b == c1 == c2)
check("both methods equal the literal brute force on %d small cases" % len(small), ok_small)
sig = (1, 9, 2, 8, 3, 7, 4, 6, 5)
check("Remark 2.7: 192837465 1-packs 2 occurrences of 15243 (windows at positions 1 and 5)",
      all(order_iso(sig[t * 4:t * 4 + 5], parse("15243")) for t in range(2)))

print("Anchors from page 48 (j = 1..7)")
catalan = [comb(2 * j, j) // (j + 1) for j in range(1, 8)]
cls = ["1324-2", "14253-3", "136245-3", "142536-4", "1376245-3", "369247815-5", "162738495-7"]
ok_cat = True
for c in cls:
    s, m = c.split("-")
    seq1 = [count_m1(parse(s), int(m), j) for j in range(1, 8)]
    seq2 = [count_m2(parse(s), int(m), j) for j in range(1, 8)]
    print("   %-12s %s" % (c, seq1))
    ok_cat &= (seq1 == seq2 == catalan)
check("the seven combinations listed in the Catalan class give C_1..C_7 = %s by both methods" % catalan, ok_cat)
a = [count_m1(parse("125634"), 2, j) for j in range(1, 8)]
b = [count_m2(parse("167359248"), 3, j) for j in range(1, 8)]
c = [count_m1(parse("163425"), 2, j) for j in range(1, 8)]
print("   125634-2:", a, " 163425-2:", c, " 167359248-3:", b)
check("the triple 125634 and 163425 with overlap 2 and 167359248 with overlap 3 (page 48) has one enumeration for "
      "j = 1..7", a == b == c)

# ---------------------------------------------------------------------------------------------------------------
print("The witness")
P1, M1 = (5, 1, 10, 6, 2, 11, 7, 3, 12, 8, 4, 13, 9), 10
P2, M2 = (1, 5, 10, 13, 2, 6, 9, 12, 3, 7, 8, 11, 4), 9
check("pi1 and pi2 are permutations of 1..13", sorted(P1) == sorted(P2) == list(range(1, 14)))
check("the overlaps 10 and 9 lie in 1..K-2 = 1..11 (overlap K-1 is excluded by footnote 2)",
      1 <= M1 <= 11 and 1 <= M2 <= 11)


def rel(w):
    return tuple(sorted(range(len(w)), key=lambda i: w[i]))


check("for both, the length-m prefix and suffix have the same relative order (consecutive windows are compatible)",
      rel(P1[:M1]) == rel(P1[-M1:]) and rel(P2[:M2]) == rel(P2[-M2:]))
JMAX = 9
s1 = [count_m1(P1, M1, j) for j in range(1, JMAX + 1)]
s2 = [count_m1(P2, M2, j) for j in range(1, JMAX + 1)]
print("   method 1, pi1 overlap 10:", s1, flush=True)
print("   method 1, pi2 overlap  9:", s2, flush=True)
t1 = [count_m2(P1, M1, j) for j in range(1, JMAX + 1)]
t2 = [count_m2(P2, M2, j) for j in range(1, JMAX + 1)]
check("method 2 reproduces both sequences for j = 1..%d" % JMAX, s1 == t1 and s2 == t2)
check("pi1: 1, 4, 25, 196, 1764, 19188, 242829, 3444967, 53294948",
      s1 == [1, 4, 25, 196, 1764, 19188, 242829, 3444967, 53294948])
check("pi2: 1, 4, 25, 196, 1764, 17424, 184041, 2044900, 23639044",
      s2 == [1, 4, 25, 196, 1764, 17424, 184041, 2044900, 23639044])
check("the two enumerations agree for j = 1..5", s1[:5] == s2[:5])
check("they differ at j = 6 (19188 against 17424) and at j = 7, inside the paper's range of 1..7 occurrences",
      s1[5] != s2[5] and s1[6] != s2[6])
cat = [comb(2 * j, j) // (j + 1) for j in range(1, JMAX + 1)]
check("observation: pi2's sequence is C_j^2 for j = 1..%d" % JMAX, s2 == [c * c for c in cat])
n6 = (13 + 5 * 3, 13 + 5 * 4)
print("   at j = 6 the permutations have length %d (pi1) and %d (pi2)" % n6)

# ---------------------------------------------------------------------------------------------------------------
print("Planted defects")
Q1 = list(P1)
Q1[0], Q1[1] = Q1[1], Q1[0]
check("planted: swapping the first two entries of pi1 changes the count at j = 2 (both methods agree on the change)",
      count_m1(tuple(Q1), M1, 2) == count_m2(tuple(Q1), M1, 2) != s1[1])
check("planted: overlap 9 instead of 10 for pi1 gives a different sequence by j = 3",
      [count_m1(P1, 9, j) for j in (1, 2, 3)] != s1[:3])
check("planted: the brute force rejects a permutation whose second window is not order-isomorphic",
      not all(order_iso(s[t * 2:t * 2 + 4], parse("1324")) for t in range(2) for s in [(1, 3, 2, 4, 6, 5)]))

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
