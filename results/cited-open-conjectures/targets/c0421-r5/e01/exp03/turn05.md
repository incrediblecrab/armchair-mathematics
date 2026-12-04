REPORT:

No counterexample was found. The prescribed inertia profile produced the predicted collision-free prefix, but even the largest explicit example, \(\ell=11\) and \(p=1{,}825{,}903{,}271\), has a certified full-range survivor. With \(m=(p-1)/2=912{,}951{,}635\),
\[
31^m\equiv-1\pmod p,\qquad
\prod_{r=0}^{m}Q_r(31)\equiv59{,}824{,}088\pmod p.
\]
Thus \(31\) is a nonresidue and **none** of the required rows vanishes there. The first two nonresidues, \(11\) and \(22\), do vanish, first at rows \(307{,}818{,}529\) and \(500{,}943{,}844\), respectively.

At this prime the complete nonresidue hit list through \(R=10\) was:

| Row \(r\) | Nonresidues \(c\) with \(Q_r(c)=0\bmod p\) |
|---:|---|
| 6 | 1225401239 |
| 8 | 97446614, 1039202821, 1362313908 |
| 10 | 471129525, 1071544091, 1189607299, 1544047201, 1585782388 |

Hence \((I_{10},E_{10},S_{10})=(9,0,912{,}951{,}626)\). To reproduce the full certificate, start with \(A_0=A_1=1\), iterate
\[
A_{r+1}=(2r+1)c^{\,r\bmod2}A_r-r^2A_{r-1}\pmod p,
\]
and multiply \(A_r/r!\) for \(0\le r\le m\). These factors are exactly \(Q_r(c)\). The normalized Legendre recurrence independently gave the same product.

The local reduction and packet checks passed for all **1,718 rows** across odd primes \(\ell\le127\). Among \(2\ell<p\le30{,}000\), all 206 good primes matching the signed profile for \(\ell=5\), and all six for \(\ell=7\), had a full-range survivor. For \(\ell=7\), exhaustive counts at \(p=239,12671,12841\) gave respectively **65 of 119**, **3718 of 6335**, and **3839 of 6420** nonresidues surviving the full range. The prime search checked the signed Frobenius cycle type in each row; it did not assume that those rowwise types uniquely identify a conjugacy class in the compositum.

**Verdict:** the hypothesis is productive for constructing distinct hits, not promising for covering all nonresidues. There is also an elementary size obstruction: whenever \(\ell\) is the least positive nonresidue, as in the matching \(\ell=5,7,11\) examples, one must have \(p>\ell(\ell-1)\). Otherwise \(k=\lceil p/\ell\rceil\) and \(k\ell-p\) are both positive and smaller than \(\ell\), hence both squares modulo \(p\); their quotient is \(\ell\bmod p\), a contradiction. The evidence favors Conjecture 1.7 in this family, without settling it in general.
