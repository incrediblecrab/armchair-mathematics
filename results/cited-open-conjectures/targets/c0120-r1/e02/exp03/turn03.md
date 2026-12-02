REPORT:

**No counterexample.** For all 35 positive triples \((r,t,h)\) with \(r+t+h\le7\), I expanded \(L=p_{16}^r p_{36}^t p_{35}^h\) by Ptolemy and tested every occupied \(p_{47}\)-slice with right exponents \((-k,-k,-k)\). All 84,847 nonzero slices had interval support and were unimodal. All 247,778 log-concavity inequalities with positive neighbors were strict.

| \(k\) | Nonzero slices | Positive-neighbor tests | Minimum \(a_q^2/(a_{q-1}a_{q+1})\) |
|---:|---:|---:|---:|
| 2 | 16,653 | 46,902 | \(5/3\) |
| 4 | 25,375 | 73,670 | \(1214404/734463\) |
| 8 | 42,819 | 127,206 | \(779689/477744\) |

The closest case was \((r,t,h,k)=(3,3,1,8)\). Fix the exponents of \((p_{02},p_{24},p_{04},p_{57})\) to \((0,-4,-3,-6)\), that of \(p_{07}\) to \(13\), and the three right exponents to \((-8,-8,-8)\). The exact coefficients at \(p_{47}\)-exponents \(0,1,2\) were \((16285389120,26728621920,26879973120)\).

**Increasing \(k\) cannot produce a failure for these 35 left products on the specified right fiber.** To check this, write \(a_q=\sum_j W_jL_{q,j}\) and expand \(a_q^2-a_{q-1}a_{q+1}\) in weight products \(W_jW_J\), combining symmetric pairs. There were 5,411 negative pair coefficients. But at each fixed \(j+J\), ordering pairs by increasing \(J-j\) gave **no negative partial sum in 50,532 prefix checks**. The kernel weights \(W_j=\binom{2k}{k}\binom{k}{\ell-k-j}^2\), extended by zero, are log-concave with interval support. Thus \(W_jW_J\) is nonincreasing in that order, so summation by parts makes every fixed-sum contribution nonnegative. All 12,690 consecutive blocks of occupied columns also had gapless union of \(q\)-supports, giving unimodality for every \(k\).

The proposed negative cross terms are real, but they cannot overturn the inequality in this test. This rules out the specified separator mechanism through left degree seven, not the general conjecture.
