#!/usr/bin/env python3
"""Gate for results/alternating-word-entropy.

Setting (H. Ma and W. Zhang, arXiv:2611.01064v1, pages 2-3; the conjecture as restated by A. Atashpendar et al.,
arXiv:1802.00703v2, page 2): a uniform binary input of length n + k passes through a channel that deletes exactly k
symbols; y of length n is received. The posterior of x is e(y, x)/Z with e(y, x) the number of embeddings of y in x
and Z = 2^k C(n+k, k), so H_{D,k}(y) = log Z - Phi/Z with Phi = sum_x e log e. At fixed n and k, H(y) > H(y') iff
Q(y) < Q(y') where Q = prod_x e(y,x)^e(y,x) (an integer; Ma-Zhang page 10).

Claim: n = 64, k = 3, y = (01)^16 (10)^16 has Q(y) < Q(A_64), so H_{D,3}(y) > H_{D,3}(A_64): the alternating word is not
a maximizer. This refutes the maximization half of the Atashpendar-Roscoe-Ryan conjecture (read for all n and k) and
the first part of Ma-Zhang's Conjecture 6.2 (page 11).

Methods for the histogram of e(y, x):
  A. enumerate all 2^k C(n+k, k) insertion events (split points and inserted bits); the number of events producing x is
     e(y, x) (each embedding of y in x is exactly one event);
  B. collect the distinct x, check their number against the Levenshtein count sum_{i<=k} C(n+k, i), and recount
     e(y, x) for each by a banded subsequence-counting dynamic program.
Q is compared exactly in two ways: by prime exponents of the ratio, and as two explicit big integers.
A_n's histogram is also checked against the closed form of Ma-Zhang Theorem 5.3 (page 9).
Standard library only. Exit 0 only if every check passes.
"""
import itertools
import math
import sys
import time
from collections import Counter

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


def A(n):
    return ('01' * n)[:n]


def Z(n, k):
    return 2 ** k * math.comb(n + k, k)


# ---------------------------------------------------------------- method A: insertion events
def events(y, k, alphabet='01'):
    """Counter x -> number of (split points, inserted bits) events producing x, i.e. e(y, x)."""
    n = len(y); C = Counter()
    for s in itertools.combinations_with_replacement(range(n + 1), k):
        cuts = (0,) + s + (n,)
        pieces = [y[cuts[i]:cuts[i + 1]] for i in range(k + 1)]
        for b in itertools.product(alphabet, repeat=k):
            parts = [pieces[0]]
            for i in range(k):
                parts.append(b[i]); parts.append(pieces[i + 1])
            C[''.join(parts)] += 1
    return C


def hist_A(y, k):
    return Counter(events(y, k).values())


# ---------------------------------------------------------------- method B: banded subsequence DP
def embed_count(y, x, band=-1):
    """number of embeddings of y in x; only states with j - i <= band (default |x| - |y|) can reach the end."""
    n = len(y); L = len(x); k = L - n if band == -1 else (L if band is None else band); dp = [1] + [0] * n
    for j in range(1, L + 1):
        c = x[j - 1]
        for i in range(min(n, j), max(1, j - k) - 1, -1):
            if y[i - 1] == c:
                dp[i] += dp[i - 1]
    return dp[n]


def hist_B(y, k, xs):
    return Counter(embed_count(y, x) for x in xs)


# ---------------------------------------------------------------- exact comparison
def factor(m):
    f = Counter(); p = 2
    while p * p <= m:
        while m % p == 0:
            f[p] += 1; m //= p
        p += 1
    if m > 1:
        f[m] += 1
    return f


def prime_exponents(h):
    ex = Counter()
    for m, c in h.items():
        for p, a in factor(m).items():
            ex[p] += a * m * c
    return ex


def cmp_primes(h1, h2):
    """sign of Q(h1) - Q(h2), the ratio's prime exponents, and the bit lengths of its numerator and denominator."""
    e1, e2 = prime_exponents(h1), prime_exponents(h2); num = 1; den = 1; ratio = {}
    for p in sorted(set(e1) | set(e2)):
        d = e1[p] - e2[p]
        if d:
            ratio[p] = d
        if d > 0:
            num *= p ** d
        elif d < 0:
            den *= p ** (-d)
    return (num > den) - (num < den), ratio, num.bit_length(), den.bit_length()


def Q_int(h):
    q = 1
    for m, c in h.items():
        q *= m ** (m * c)
    return q


def cmp_bigint(h1, h2):
    a, b = Q_int(h1), Q_int(h2)
    return (a > b) - (a < b)


def H(h, n, k):
    z = Z(n, k)
    return math.log2(z) - sum(c * m * math.log2(m) for m, c in h.items()) / z


def thm53(n):
    """Ma-Zhang Theorem 5.3: positive histogram of e(A_n, x) over x in {0,1}^(n+3), coincident rows combined."""
    h = Counter()
    for m, c in [(1, 4), (2, 3 * n), (3, 2 * n), (4, n * n), (6, n * (n - 1)), (8, math.comb(n, 3)),
                 (2 * n, n), (2 * n + 1, 2), (n + 1, 2)]:
        if c:
            h[m] += c
    return h


# ================================================================ the witness
n, k = 64, 3
y = '01' * 16 + '10' * 16
a = A(64)
check("y = (01)^16 (10)^16 has length 64 and differs from A_64 = (01)^32 by one doubled symbol in the middle",
      len(y) == 64 and y[:32] == a[:32] and y[31:33] == '11' and sum(u != v for u, v in zip(y, a)) == 32)

EyA = events(y, k); EaA = events(a, k)
hyA, haA = Counter(EyA.values()), Counter(EaA.values())
check("method A: total embeddings equal Z = 8 C(67,3) = 383240 for both words",
      sum(m * c for m, c in hyA.items()) == Z(64, 3) == 383240 and sum(m * c for m, c in haA.items()) == 383240)
lev = sum(math.comb(n + k, i) for i in range(k + 1))
check("both words have exactly sum_{i<=3} C(67,i) = 50184 distinct supersequences (Levenshtein's count)",
      len(EyA) == len(EaA) == lev == 50184)
hyB, haB = hist_B(y, k, EyA.keys()), hist_B(a, k, EaA.keys())
check("method B (banded DP per supersequence) reproduces both histograms of method A", hyB == hyA and haB == haA)
check("printed anchor: A_64's histogram equals Ma-Zhang Theorem 5.3 (page 9)", haA == thm53(64))

sgn, ratio, nb, db = cmp_primes(hyA, haA)
check("exact comparison 1 (prime exponents): Q(y) < Q(A_64); the ratio is 3^28089 5^75 11^4158 13^65 17^4352 67^134 "
      "/ (2^76566 43^258), numerator 77921 bits, denominator 77966 bits",
      sgn == -1 and ratio == {2: -76566, 3: 28089, 5: 75, 11: 4158, 13: 65, 17: 4352, 43: -258, 67: 134}
      and (nb, db) == (77921, 77966))
check("exact comparison 2 (explicit big integers Q): Q(y) < Q(A_64)", cmp_bigint(hyB, haB) == -1)
Hy, Ha = H(hyA, 64, 3), H(haA, 64, 3)
print("      H(y) = %.10f   H(A_64) = %.10f   difference = %.6e bits" % (Hy, Ha, Hy - Ha), flush=True)
check("numerically H(y) - H(A_64) = 1.1867e-4 bits (15.5311827 against 15.5310641)",
      abs(Hy - 15.5311827) < 1e-6 and abs(Ha - 15.5310641) < 1e-6 and abs((Hy - Ha) - 1.1867e-4) < 1e-8)
check("the complement of y gives the same histogram (so A_64's complement is beaten too)",
      hist_A(''.join('1' if c == '0' else '0' for c in y), k) == hyA)

# ================================================================ controls
h2y, h2a = hist_A(y, 2), hist_A(a, 2)
check("control k = 2 at n = 64: A_64 beats y (Q(A_64) < Q(y)), as Ma-Zhang Theorem 2.2 proves",
      cmp_primes(h2y, h2a)[0] == 1 and cmp_bigint(h2y, h2a) == 1)

exh = True
for m in range(1, 10):
    hs = {}
    for t in itertools.product('01', repeat=m):
        w = ''.join(t); hs[w] = hist_A(w, 3)
    qs = {w: Q_int(h) for w, h in hs.items()}
    qmin = min(qs.values())
    arg = sorted(w for w, q in qs.items() if q == qmin)
    exh &= arg == sorted({A(m), ''.join('1' if c == '0' else '0' for c in A(m))})
check("control: exhaustive over all received words of length n = 1..9, the k = 3 maximizers are exactly A_n and its "
      "complement (agrees with Ma-Zhang Proposition 6.1(1))", exh)

t53 = all(hist_A(A(m), 3) == thm53(m) for m in range(4, 21))
check("Ma-Zhang Theorem 5.3 matches method A for A_n, n = 4..20", t53)

scan = {}
for m in range(12, 73, 4):
    ym = '01' * (m // 4) + '10' * (m // 4)
    hy_, ha_ = hist_A(ym, 3), hist_A(A(m), 3)
    scan[m] = (cmp_primes(hy_, ha_)[0], H(hy_, m, 3) - H(ha_, m, 3), ha_ == thm53(m))
    print("      n = %2d   sign(Q(y_n) - Q(A_n)) = %+d   H(y_n) - H(A_n) = %+.4e   [%.1fs]"
          % (m, scan[m][0], scan[m][1], time.time() - T0), flush=True)
check("family y_n = (01)^(n/4) (10)^(n/4): A_n wins for n = 12, 16, ..., 60 and loses for n = 64, 68, 72",
      all(scan[m][0] == 1 for m in range(12, 61, 4)) and all(scan[m][0] == -1 for m in (64, 68, 72)))
check("family: A_n's histogram matches Theorem 5.3 at every scanned n", all(v[2] for v in scan.values()))
y60 = '01' * 15 + '10' * 15
E60 = events(y60, 3)
check("method B confirms the sign change: at n = 60, recounted by the banded DP, A_60 still wins",
      cmp_bigint(hist_B(y60, 3, E60.keys()), thm53(60)) == 1)

# ================================================================ planted defects
bad = Counter(hyA); m0 = max(bad); bad[m0] -= 1; bad[m0 - 1] += 1
check("planted: moving one supersequence to a neighbouring multiplicity breaks the total-embeddings check",
      sum(m * c for m, c in bad.items()) != Z(64, 3))
check("planted: inserting only zeros (dropping the inserted bits) breaks the total and the supersequence count",
      sum(events(y, 3, alphabet='0').values()) != Z(64, 3) and len(events(y, 3, alphabet='0')) != lev)
check("planted: comparing a word with itself gives a tie in both comparisons",
      cmp_primes(hyA, hyA)[0] == 0 and cmp_bigint(hyA, hyB) == 0)
check("the band restriction only skips dead states: an unbanded DP gives the same e(y, x) on 3000 supersequences",
      all(embed_count(y, x, band=None) == embed_count(y, x) for x in itertools.islice(EyA, 3000)))
check("planted: a band of width 2 instead of k = 3 undercounts some e(y, x)",
      any(embed_count(y, x, band=2) != EyA[x] for x in EyA))

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
