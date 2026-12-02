#!/usr/bin/env python3
"""Gate for results/hlavinka-weak-boolean-patterns (J. Hlavinka, arXiv:2611.12751v1, Conjecture 5.5).

Definition 5.2: w in S_n is weak k-boolean if there exists a reduced word for w which only uses each elementary
transposition s_1, ..., s_{n-1} at most k times. Conjecture 5.5: weak k-booleanness is a pattern avoidance condition.

Witness: w = 5 6 4 3 7 11 10 9 8 2 1 in S_11 has a reduced word of length 30 using each of s_1..s_10 exactly three
times, so it is weak 3-boolean. Its pattern w' = 5 6 4 3 10 9 8 7 2 1 (delete the entry 7) has 28 inversions, while
a word using each of s_1..s_9 at most three times has length at most 27; so w' is not weak 3-boolean. A pattern
avoidance class is closed under taking patterns, so weak 3-booleanness is not one.

Standard library only. The word is replayed twice (right action on positions; left action on values in reverse
order), inversions are counted twice (all pairs; merge sort). Then planted defects. Exit 0 only if every check passes.
"""
import sys
from itertools import combinations
from collections import Counter

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


W = [5, 6, 4, 3, 7, 11, 10, 9, 8, 2, 1]
WORD = [10, 9, 10, 4, 5, 1, 2, 3, 4, 5, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 6, 7, 8, 9, 6, 7, 1, 2, 8, 3]
PATTERN = [5, 6, 4, 3, 10, 9, 8, 7, 2, 1]


def inv_pairs(w):
    return sum(1 for i, j in combinations(range(len(w)), 2) if w[i] > w[j])


def inv_merge(w):
    def sort(a):
        if len(a) <= 1:
            return a, 0
        mid = len(a) // 2
        l, x = sort(a[:mid])
        r, y = sort(a[mid:])
        out, c, i, j = [], x + y, 0, 0
        while i < len(l) and j < len(r):
            if l[i] <= r[j]:
                out.append(l[i])
                i += 1
            else:
                out.append(r[j])
                c += len(l) - i
                j += 1
        return out + l[i:] + r[j:], c
    return sort(list(w))[1]


def replay_right(word, n):
    """Product s_{i1} s_{i2} ... in one-line notation: right multiplication by s_i swaps positions i, i+1.
    Returns the permutation and whether every letter raised the length by one (the word is reduced)."""
    w, reduced = list(range(1, n + 1)), True
    for i in word:
        if w[i - 1] > w[i]:
            reduced = False
        w[i - 1], w[i] = w[i], w[i - 1]
    return w, reduced


def replay_left(word, n):
    """The same product built the other way: left multiplication by s_i swaps the values i and i+1, letters taken last to first."""
    w = list(range(1, n + 1))
    for i in reversed(word):
        w = [i + 1 if v == i else i if v == i + 1 else v for v in w]
    return w


def delete_entry(w, value):
    """Remove the entry `value` from w and standardise the rest to 1..n-1."""
    return [v - 1 if v > value else v for v in w if v != value]


def is_pattern(p, w):
    """p occurs in w: some subsequence of w is order-isomorphic to p (checked over all index sets)."""
    k = len(p)
    for idx in combinations(range(len(w)), k):
        sub = [w[i] for i in idx]
        if all((sub[a] < sub[b]) == (p[a] < p[b]) for a in range(k) for b in range(k)):
            return True
    return False


def main():
    n = len(W)
    check("w = 5 6 4 3 7 11 10 9 8 2 1 is a permutation of 1..11", sorted(W) == list(range(1, 12)))
    prod, reduced = replay_right(WORD, n)
    check("the 30-letter word multiplies to w (positions, left to right) and every letter adds an inversion, so it is reduced",
          prod == W and reduced)
    check("the same word multiplies to w built the other way (values, right to left)", replay_left(WORD, n) == W)
    check("inv(w) = 30 by both counters, equal to the word length", inv_pairs(W) == inv_merge(W) == len(WORD) == 30)
    counts = Counter(WORD)
    check("each of s_1..s_10 occurs exactly three times in the word, so w is weak 3-boolean", sorted(counts) == list(range(1, 11)) and set(counts.values()) == {3})
    print("      letter counts:", dict(sorted(counts.items())))

    p = delete_entry(W, 7)
    check("deleting the entry 7 (position 5) and standardising gives w' = 5 6 4 3 10 9 8 7 2 1", p == PATTERN)
    check("w' is a pattern of w (exhaustive check over 10-element subsequences)", is_pattern(PATTERN, W))
    check("inv(w') = 28 by both counters", inv_pairs(PATTERN) == inv_merge(PATTERN) == 28)
    check("every reduced word for w' has length 28 > 27 = 3 x 9, the most a word over s_1..s_9 using each at most three times can have, "
          "so w' is not weak 3-boolean", inv_pairs(PATTERN) > 3 * (len(PATTERN) - 1))
    check("among the eleven single-entry deletions of w, only deleting 7 exceeds the count",
          [v for v in range(1, 12) if inv_pairs(delete_entry(W, v)) > 3 * 9] == [7])

    # ---- planted defects
    bad = list(WORD)
    bad[7] = 6
    prod, reduced = replay_right(bad, n)
    check("plant: changing one letter of the word breaks the product or reducedness", not (prod == W and reduced))
    bad2 = WORD[:12] + [WORD[13], WORD[12]] + WORD[14:]
    check("plant: swapping two adjacent non-commuting letters is caught", replay_right(bad2, n)[0] != W)
    check("plant: the counting certificate does not fire for the deletion of entry 1 (20 inversions <= 27)",
          inv_pairs(delete_entry(W, 1)) == 20 and not inv_pairs(delete_entry(W, 1)) > 27)
    q = [2, 1, 3]
    check("plant: is_pattern rejects 321 in 2 1 3 and accepts 21 in it", (not is_pattern([3, 2, 1], q)) and is_pattern([2, 1], q))
    import random
    rng = random.Random(1)
    agree = True
    for _ in range(300):
        v = list(range(1, 12))
        rng.shuffle(v)
        agree = agree and inv_pairs(v) == inv_merge(v)
    check("plant: the two inversion counters agree on 300 random permutations of 11", agree)
    check("plant: a non-reduced word (s_1 s_1) is flagged as not reduced", not replay_right([1, 1], 3)[1])

    print("%d of %d checks passed" % (sum(OK), len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
