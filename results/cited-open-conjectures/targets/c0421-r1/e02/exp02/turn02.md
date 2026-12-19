REPORT:

**No counterexample among the 32 primes.** The seven curve rows hit more nonresidues than the seven control rows at every prime, but their largest coverage was only \(61/5354\) (1.14%), at \(p=10709\). The excess is real in this sample, but it does not come close to covering the nonresidues.

At \(p=10709\), \(k=714\). The rows \(ik-1\), in order \(i=1,\ldots,7\), hit \(2,1,2,0,54,3,1\) nonresidues, with **61 distinct hits** versus **7** for the control. Of the 5293 nonresidues left uncovered, the remaining rows hit 2241, so the final cofactor has degree **3052**, not zero. An exact survivor certificate is
\[
7^{5354}\equiv10708=-1\pmod{10709},\qquad
\prod_{r=0}^{5354}Q_r(7)\equiv5947\pmod{10709}.
\]

Across all 32 primes, the curve rows hit **1175** distinct \((p,c)\) pairs out of **177493**, versus **104** for the control. The single elliptic-quotient row \(5k-1\) accounted for **1075** of the 1175 pairs; **1074** of those were missed by all six other curve rows. Thus the hypothesis predicts an excess over the control, but the data point to one row as its main source. **104571** pairs survived the full row range, favoring the conjecture without proving it.

Exact results below: \(h\) and \(h_+\) are the distinct hit counts for \(ik-1\) and \(ik+1\); \(S\) is the full survivor count. Each \((c,B)\) certifies a survivor with \(c^m=-1\) and \(B=\prod_{r=0}^m Q_r(c)\ne0\) modulo the indicated prime.

```text
    p   h  h+     S    c      B  |     p   h  h+     S    c      B
10079  20   3  2945   11   3343  | 11069  42   3  3306    3  10310
10139  30   3  2947    8   8911  | 11159  22   5  3254    7   9889
10169  27   5  2998    3   9745  | 11279  21   3  3316    7   5095
10259  23   5  3003    2   9036  | 11369  39   1  3349   11   1313
10289  22   3  3047    6   1187  | 11399  21   2  3363   13   6198
10499  23   2  3094    6   2576  | 11489  34   2  3457    6   1768
10529  50   2  3072    3    748  | 11519  41   1  3454    7   4437
10559  26   5  3083   23   3401  | 11549  50   9  3413    3   3522
10589  45   3  3099    3   1825  | 11579  34   1  3386    2   5280
10709  61   7  3052    7   5947  | 11699  42   5  3488   10   3663
10739  34   0  3170    2     10  | 11789  66   3  3431   10  10744
10799  25   5  3213   23   3373  | 11909  67   0  3447    3   1893
10859  28   4  3212    2  10115  | 11939  29   1  3567    8   5229
10889  47   2  3221    3   6656  | 11969  27   2  3539    3   4087
10949  54   3  3251    3   3152  | 12119  42   4  3560   14   9579
10979  21   8  3274    6    529  | 12149  62   2  3560   10   2199
```

To reproduce the counts or certificates, start with \(q_0=q_1=1\) and compute
\[
(r+1)q_{r+1}=(2r+1)c^{\,r\bmod2}q_r-rq_{r-1}\pmod p.
\]
The Legendre recurrence gives \(q_r=Q_r(c)\). Counting each nonresidue only once when a selected row vanishes gives exactly the requested gcd degree, since \(X^m+1\) has the nonresidues as its simple roots.
