REPORT:

**H1 is excluded.** At the parent’s minimizer \(s=-62613/37154\), the exact maximum over all fractional packings is
\[
\max G(s)=-\frac{443210579234829}{8972728154}<0.
\]
This bounds every labeled integral packing, including those using ambient-rank-six blocks. Since \(G(0)>0\) and its coefficients are nonnegative, every quadratic \(G\) has one root below \(s\) and one between \(s\) and \(0\). A degree drop also preserves real-rootedness. Thus every dual Chow polynomial in this family has only negative real zeros.

The parent has \((A,B,C)=(45090,250452,74308)\), with \(R=145199547/31023590\). Its 4,475 rank-four flats split as \(119,3393,963\) by line-component rank \(0,1,2\). The enumeration found **1,489 rank-five and 122 rank-six candidate blocks**. It is exhaustive: every spanning four-closed subset of \(P\) contains a rank-four flat and an outside point, and all 4,347 such seeds forced all of \(P\). Flag counts and an independent augmented-polynomial recursion agreed for the parent and all 1,611 corrections. Every individual block raised \(G(s)\), but the fractional optimum recovered only **70.2%** of the deficit.

A compact integer dual certificate suffices to check the exclusion without reproducing the exact optimizer. Assign each old rank-four flat the following price, according to its line rank and the size of its \(P\)-component:

| Line rank | \(P\)-component sizes | Respective prices |
|---:|---|---|
| 0 | 18, 19, 28 | 589, 520, 0 |
| 1 | 6, 7, 9, 10 | 7, 0, 25, 112 |
| 2 | 2, 3, 4 | 22, 17, 0 |

These prices round up a verified rational dual solution, so each block’s contained flats pay at least its gain \(\Delta_S(s)\). Their total is \(118665\), strictly less than the parent deficit \(-G_0(s)=3082750839/18577\). The changed incidences therefore do not yield a counterexample; Conjecture 7.3 remains open in general.
