#!/usr/bin/env python3
"""Gate for results/chen-infinite-q-log-convexity (W. Y. C. Chen, arXiv:0806.3392v2, Conjectures 1.4 and 1.8).

Standard library only, exact integer arithmetic, no files or network. Recomputes every number stated in README.md:
  P_n(x) = sum_k P_{n,k} x^k, P_{n,k} = #permutations of [n] whose longest increasing subsequence has length k
           (method A: RSK / hook length formula; method B: brute force over all permutations with patience sorting);
  M_2n(x) = sum_k M_{2n,k} x^k, M_{2n,k} = #matchings of [2n] with crossing number k, a noncrossing matching having
           crossing number 1 as in Chen (method A: oscillating-tableau walks; method B: brute force over all matchings);
  H{A_i} = {A_{i-1} A_{i+1} - A_i^2} iterated three times (method A: coefficient lists; method B: Kronecker substitution
           into big integers), at index 5, where H^3 depends on A_2..A_8 only.
Then plants defects and checks that the tests catch them. Exit 0 only if every check passes.
"""
import sys
import bisect
from math import factorial
from itertools import permutations

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


# ---------------------------------------------------------------- Chen's printed tables (rendered pages 2-3 and 5-6)
# P_n: coefficients of x^0, x^1, ..., x^n.
P_PRINTED = {
    1: [0, 1], 2: [0, 1, 1], 3: [0, 1, 4, 1], 4: [0, 1, 13, 9, 1], 5: [0, 1, 41, 61, 16, 1],
    6: [0, 1, 131, 381, 181, 25, 1], 7: [0, 1, 428, 2332, 1821, 421, 36, 1],
    8: [0, 1, 1429, 14337, 17557, 6105, 841, 49, 1],
    9: [0, 1, 4861, 89497, 167449, 83029, 16465, 1513, 64, 1],
    10: [0, 1, 16795, 569794, 1604098, 1100902, 296326, 38281, 2521, 81, 1]}
# M_2n, keyed by n: coefficients of x^0, x^1, ..., x^n.
M_PRINTED = {
    1: [0, 1], 2: [0, 2, 1], 3: [0, 5, 9, 1], 4: [0, 14, 70, 20, 1], 5: [0, 42, 552, 315, 35, 1],
    6: [0, 132, 4587, 4730, 891, 54, 1], 7: [0, 429, 40469, 71500, 20657, 2002, 77, 1],
    8: [0, 1430, 377806, 1110174, 468650, 64960, 3900, 104, 1],
    9: [0, 4862, 3707054, 17850170, 10717004, 2005830, 167484, 6885, 135, 1],
    10: [0, 16796, 37958960, 298110266, 250367036, 61205916, 6681255, 376770, 11305, 170, 1]}

CLAIM_P = (27, -2761419280)          # H^3{P_n} at index 5: coefficient of x^27
CLAIM_M = (26, -2905300995989576)    # H^3{M_2n} at index 5: coefficient of x^26
M20_X4_RECOMPUTED = 250367636


# ---------------------------------------------------------------- P_n, method A: sum of (f^lambda)^2 over lambda with lambda_1 = k
def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p


def f_lambda(p):
    conj = [sum(1 for r in p if r > j) for j in range(p[0])]
    hooks = 1
    for i, r in enumerate(p):
        for j in range(r):
            hooks *= (r - j - 1) + (conj[j] - i - 1) + 1
    return factorial(sum(p)) // hooks


def P_rsk(n):
    c = [0] * (n + 1)
    for p in partitions(n):
        c[p[0]] += f_lambda(p) ** 2
    return c


# ---------------------------------------------------------------- P_n, method B: every permutation, patience sorting
def lis_length(seq):
    tails = []
    for v in seq:
        i = bisect.bisect_left(tails, v)
        if i == len(tails):
            tails.append(v)
        else:
            tails[i] = v
    return len(tails)


def P_brute(n):
    c = [0] * (n + 1)
    for p in permutations(range(n)):
        c[lis_length(p)] += 1
    return c


# ---------------------------------------------------------------- M_2n, method A: oscillating tableaux with at most k rows
def walks(n, k):
    """Number of walks of 2n steps (add or remove one box) from the empty shape back to it, through shapes with at most k rows.
    By Chen, Deng, Du, Stanley and Yan (2007) this is the number of matchings of [2n] with no (k+1)-crossing."""
    cur = {(): 1}
    for _ in range(2 * n):
        nxt = {}
        for sh, w in cur.items():
            s = list(sh)
            for i in range(len(s) + 1):
                if i < k and (i == 0 or s[i - 1] > (s[i] if i < len(s) else 0)):
                    t = s + ([0] if i == len(s) else [])
                    t[i] += 1
                    t = tuple(t)
                    nxt[t] = nxt.get(t, 0) + w
            for i in range(len(s)):
                if i == len(s) - 1 or s[i] > s[i + 1]:
                    t = s[:]
                    t[i] -= 1
                    t = tuple(x for x in t if x)
                    nxt[t] = nxt.get(t, 0) + w
        cur = nxt
    return cur.get((), 0)


def M_walks(n):
    v = [walks(n, k) for k in range(n + 1)]
    return [0] + [v[k] - v[k - 1] for k in range(1, n + 1)]


# ---------------------------------------------------------------- M_2n, method B: every matching, crossing number from the definition
def matchings(points):
    if not points:
        yield []
        return
    a = points[0]
    for j in range(1, len(points)):
        rest = points[1:j] + points[j + 1:]
        for m in matchings(rest):
            yield [(a, points[j])] + m


def crossing_number(m):
    """Largest k with arcs a_1<...<a_k<b_1<...<b_k (k mutually crossing arcs); a noncrossing matching gives 1.
    Such a family is a set of arcs all spanning one gap p (a <= p < b) whose right ends increase with the left ends."""
    best = 0
    top = 2 * len(m)
    for p in range(top):
        spanning = sorted((a, b) for a, b in m if a <= p < b)
        best = max(best, lis_length([b for _, b in spanning]))
    return best


def M_brute(n):
    c = [0] * (n + 1)
    for m in matchings(list(range(2 * n))):
        c[crossing_number(m)] += 1
    return c


# ---------------------------------------------------------------- the operator H, method A: coefficient lists
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def psub(a, b):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] -= x
    return r


def H_lists(seq):
    return {i: psub(pmul(seq[i - 1], seq[i + 1]), pmul(seq[i], seq[i])) for i in seq if i - 1 in seq and i + 1 in seq}


def negatives(p):
    return [(e, c) for e, c in enumerate(p) if c < 0]


# ---------------------------------------------------------------- the operator H, method B: Kronecker substitution x -> 2^SHIFT
SHIFT = 640


def encode(coeffs):
    return sum(c << (SHIFT * e) for e, c in enumerate(coeffs))


def decode(v):
    """Signed base-2^SHIFT digits of v (each digit in (-2^(SHIFT-1), 2^(SHIFT-1)])."""
    base, half, out = 1 << SHIFT, 1 << (SHIFT - 1), []
    while v:
        r = v % base
        if r > half:
            r -= base
        out.append(r)
        v = (v - r) >> SHIFT
    return out


def H3_at(values, i):
    """H^3 at index i from integers values[j] = A_j(2^SHIFT), j = i-3..i+3, without coefficient lists."""
    h = dict(values)
    for _ in range(3):
        h = {j: h[j - 1] * h[j + 1] - h[j] * h[j] for j in h if j - 1 in h and j + 1 in h}
    return decode(h[i])


def coefficient_at(p, e):
    return p[e] if e < len(p) else 0


def main():
    # ---- 1. P_n
    P_a = {n: P_rsk(n) for n in range(1, 11)}
    check("P_n, RSK: coefficients sum to n! for n = 1..10", all(sum(P_a[n]) == factorial(n) for n in P_a))
    check("P_n, RSK equals Chen's printed P_1..P_10 (pages 2-3)", all(P_a[n] == P_PRINTED[n] for n in P_a))
    P_b = {n: P_brute(n) for n in range(1, 10)}
    check("P_n, brute force over all permutations equals RSK for n = 1..9", all(P_b[n] == P_a[n] for n in P_b))

    # ---- 2. M_2n
    M_a = {n: M_walks(n) for n in range(1, 11)}
    dfact = lambda n: factorial(2 * n) // (2 ** n * factorial(n))
    check("M_2n, walks: coefficients sum to (2n-1)!! for n = 1..10", all(sum(M_a[n]) == dfact(n) for n in M_a))
    M_b = {n: M_brute(n) for n in range(1, 8)}
    check("M_2n, brute force over all matchings equals walks for n = 1..7 (135135 matchings at n = 7)", all(M_b[n] == M_a[n] for n in M_b))
    check("M_2n, walks equal Chen's printed M_2..M_18 (pages 5-6)", all(M_a[n] == M_PRINTED[n] for n in range(1, 10)))
    diff = [(e, M_PRINTED[10][e], M_a[10][e]) for e in range(11) if M_PRINTED[10][e] != M_a[10][e]]
    check("M_20: printed and recomputed differ only at x^4, printed 250367036 vs recomputed 250367636", diff == [(4, 250367036, M20_X4_RECOMPUTED)])
    check("M_20: printed coefficients sum to 19!! - 600 = %d, recomputed to 19!! = %d" % (dfact(10) - 600, dfact(10)),
          sum(M_PRINTED[10]) == dfact(10) - 600 and sum(M_a[10]) == dfact(10))

    # ---- 3. H iterates, method A
    for name, base, claim in (("P", P_a, CLAIM_P), ("M", M_a, CLAIM_M)):
        s1 = H_lists(base)
        s2 = H_lists(s1)
        s3 = H_lists(s2)
        check("%s: H^1 has no negative coefficient at indices %d..%d" % (name, min(s1), max(s1)), all(not negatives(p) for p in s1.values()))
        check("%s: H^2 has no negative coefficient at indices %d..%d" % (name, min(s2), max(s2)), all(not negatives(p) for p in s2.values()))
        neg = negatives(s3[5])
        print("      %s: negative coefficients of H^3 at index 5: %s" % (name, neg))
        lo = 27 if name == "P" else 26
        check("%s: the negative coefficients of H^3 at index 5 are exactly those of x^%d..x^34" % (name, lo), [e for e, _ in neg] == list(range(lo, 35)))
        e, c = claim
        check("%s: H^3 at index 5 has coefficient %d at x^%d (lists)" % (name, c, e), coefficient_at(s3[5], e) == c)
        # H^3 at 5 from A_2..A_8 alone
        local = {j: base[j] for j in range(2, 9)}
        t = H_lists(H_lists(H_lists(local)))
        check("%s: H^3 at index 5 is determined by A_2..A_8 alone" % name, list(t) == [5] and t[5] == s3[5])
        # ---- method B, independent code path
        kb = H3_at({j: encode(base[j]) for j in range(2, 9)}, 5)
        check("%s: Kronecker substitution gives the same H^3 at index 5, coefficient %d at x^%d" % (name, c, e),
              coefficient_at(kb, e) == c and kb == s3[5][:len(kb)] and all(x == 0 for x in s3[5][len(kb):]))
        check("%s: from Chen's printed A_2..A_8 directly, the same coefficient %d at x^%d" % (name, c, e),
              coefficient_at(H_lists(H_lists(H_lists({j: (P_PRINTED if name == 'P' else M_PRINTED)[j] for j in range(2, 9)})))[5], e) == c)

    # ---- 4. Conjecture 1.9 (Boros-Moll) is not refuted in this range: 4^m P_m(a) by two formulas, H^1..H^5 by two methods.
    # Scaling A_m by 4^m multiplies H^k at index m by a positive constant, so signs are unchanged.
    from math import comb
    bm_a = {m: [sum(2 ** k * comb(2 * m - 2 * k, m - k) * comb(m + k, m) * comb(k, l) for k in range(l, m + 1)) for l in range(m + 1)]
            for m in range(19)}
    bm_b = {}
    for m in range(19):
        tot = [0] * (m + 1)
        for k in range(m + 1):
            pw = [1]
            for _ in range(k):
                pw = pmul(pw, [1, 1])
            c = 2 ** k * comb(2 * m - 2 * k, m - k) * comb(m + k, m)
            for i, x in enumerate(pw):
                tot[i] += c * x
        bm_b[m] = tot
    check("Boros-Moll: 4^m P_m(a) from d_l(m) equals sum_k 2^k C(2m-2k,m-k) C(m+k,m) (a+1)^k for m = 0..18", bm_a == bm_b)
    s, all_nonneg = dict(bm_a), True
    for k in range(1, 6):
        s = H_lists(s)
        all_nonneg = all_nonneg and all(not negatives(p) for p in s.values())
    global SHIFT
    old, SHIFT = SHIFT, 4096
    h = {m: encode(bm_a[m]) for m in bm_a}
    for _ in range(5):
        h = {j: h[j - 1] * h[j + 1] - h[j] * h[j] for j in h if j - 1 in h and j + 1 in h}
    kron_ok = sorted(h) == sorted(s) and all(decode(h[j]) == s[j][:len(decode(h[j]))] and all(x == 0 for x in s[j][len(decode(h[j])):]) for j in h)
    SHIFT = old
    check("Boros-Moll: H^1..H^5 have no negative coefficient at any index defined from m = 0..18 (H^5 at m = 5..13); Kronecker path agrees on H^5",
          all_nonneg and kron_ok and sorted(s) == list(range(5, 14)))

    # ---- 5. planted defects: each test must reject them
    bad = {n: list(c) for n, c in P_PRINTED.items()}
    bad[5][2] += 1
    check("plant: printed-vs-recomputed comparison rejects P_5 with one coefficient off by one", not all(P_a[n] == bad[n] for n in P_a))
    bad_seq = {j: list(P_a[j]) for j in range(2, 9)}
    bad_seq[8][4] += 1
    t = H_lists(H_lists(H_lists(bad_seq)))[5]
    check("plant: the H^3 coefficient test rejects a sequence with P_8 perturbed", coefficient_at(t, CLAIM_P[0]) != CLAIM_P[1])
    kb = H3_at({j: encode(bad_seq[j]) for j in range(2, 9)}, 5)
    check("plant: the Kronecker path also sees the perturbation", coefficient_at(kb, CLAIM_P[0]) != CLAIM_P[1])
    binom = {i: [factorial(i) // (factorial(j) * factorial(i - j)) for j in range(i + 1)] for i in range(0, 9)}
    t1 = H_lists(binom)
    check("plant: the negativity detector finds nothing for (1+x)^i (H = 0) ...", all(not negatives(p) for p in t1.values()))
    lin = {i: [i] for i in range(1, 9)}
    check("... and finds -1 for the constant sequence A_i = i (H^1 = -1)", all(negatives(p) == [(0, -1)] for p in H_lists(lin).values()))
    shifted = {n: [0] + M_a[n] for n in M_a}
    ts = H_lists(H_lists(H_lists({j: shifted[j] for j in range(2, 9)})))[5]
    check("plant: multiplying every M_2n by x moves the coefficient to x^%d (so the exponent depends on Chen's convention M_2 = x)" % (CLAIM_M[0] + 8),
          coefficient_at(ts, CLAIM_M[0] + 8) == CLAIM_M[1] and coefficient_at(ts, CLAIM_M[0]) != CLAIM_M[1])
    m_bad = [(0, 1), (2, 3)]
    check("plant: crossing number of the 2-crossing {(0,2),(1,3)} is 2 and of a noncrossing pair is 1",
          crossing_number([(0, 2), (1, 3)]) == 2 and crossing_number(m_bad) == 1)

    n_ok = sum(OK)
    print("%d of %d checks passed" % (n_ok, len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
